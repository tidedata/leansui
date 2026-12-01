import Fast
import Sui.Types
import Sui.Verify
import Sui.Follow
import Sui.Bundle
import Sui.Convert
import Encoding.Zstd
import Net.Tls13
import Crypto.ZkLogin

/-! Regression tests for conformance and adversarial audit fixes. -/

open Sui
open Follow

def repByte (n : Nat) (v : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    out := out.push v
  return out

def bytesOf (xs : Array UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity xs.size
  for x in xs do
    out := out.push x
  return out

@[inline] def inlineSrl (f : ByteArray) (d s k : Nat) : ByteArray :=
  Fast.srl64 f d s k

@[inline] def inlineSll (f : ByteArray) (d s k : Nat) : ByteArray :=
  Fast.sll64 f d s k

@[inline] def inlineQuarter (f : ByteArray) (a b c d mx my : Nat) : ByteArray :=
  Fast.quarter32 f a b c d mx my

def checkVecInline : IO Unit := do
  let mut f0 := ByteArray.emptyWithCapacity (8 * 64)
  for i in [0:8 * 64] do
    f0 := f0.push ((i * 37 + 11) % 256).toUInt8
  let ok1 := if Fast.quick then inlineSrl f0 1 0 (32 + 32) == Fast.Ref.srl64 f0 1 0 (32 + 32) else true
  let ok2 := if Fast.quick then inlineSll f0 2 0 (64 + 3) == Fast.Ref.sll64 f0 2 0 (64 + 3) else true
  let ok3 := if Fast.quick then inlineQuarter f0 0 1 0 2 3 4 == Fast.Ref.quarter32 f0 0 1 0 2 3 4 else true
  IO.println s!"vec inline srl64(64): {ok1}"
  IO.println s!"vec inline sll64(67): {ok2}"
  IO.println s!"vec inline aliased quarter32: {ok3}"

def checkFollowEpochRegression : IO Unit := do
  let digest := repByte 32 0x42
  let prev : Prev := ⟨digest, 100, 5, true⟩
  let base : Checked := default
  let nextSame : Checked :=
    { base with seq := 101, verdict := vOk, epoch := 5,
                digest := repByte 32 0x99, previous := digest, txs := 1 }
  let nextGood : Checked := { nextSame with epoch := 6 }
  let h0 := Head.ofPrev prev
  let (vBad, hBad) := h0.accept nextSame
  let (vOk1, hGood) := h0.accept nextGood
  IO.println s!"post-eoe link same epoch: {linkOk prev nextSame}, accept: {verdictName vBad}, head epoch: {hBad.epoch}"
  IO.println s!"post-eoe link next epoch: {linkOk prev nextGood}, accept: {verdictName vOk1}, head epoch: {hGood.epoch}"

def checkTipSearchBound : IO Unit := do
  let mut t := TipSearch.start 1 1
  for _ in [0:300] do
    if !t.done then
      t := t.feed true
  let bounded := if t.probes <= 205 then true else false
  IO.println s!"tip search always-hit terminates: {t.done}, found: {t.found}, probes <= 205: {bounded}"

def checkBundleGuards : IO Unit := do
  -- 28-byte bundle claiming 0xFFFFFFFF entries: must fail cleanly without OOM
  let mut bad := "SUIEPOCH".toUTF8
  bad := Fast.push32 bad 1
  bad := Fast.push32 bad 0
  bad := Fast.push32 bad 0
  bad := Fast.push32 bad 0xFFFFFFFF
  let b1 := Bundle.parse bad
  IO.println s!"bundle huge entry count refused: {b1.err != ""}"

def checkCompareSets : IO Unit := do
  let a := repByte 72 1
  let b := repByte 72 2
  let (oc1, co1) := compareSets #[a, a, b] #[a, b]
  let (oc2, co2) := compareSets #[a, b] #[a, b]
  IO.println s!"duplicate output object refused: {oc1} {co1}; exact match: {oc2} {co2}"

def checkSigClassify : IO Unit := do
  -- flag 5 (zkLogin) with valid BCS shape but invalid base64 header
  let zkBad := bytesOf #[5, 0, 0, 0, 1, 65, 0, 1, 65, 1, 48, 0, 0, 0, 0, 0, 0, 0, 0, 97] ++ repByte 97 0
  IO.println s!"bad zkLogin classifySig: {classifySig zkBad 0 zkBad.size == 255}"
  -- flag 6 (passkey) with valid BCS shape but invalid clientDataJSON
  let pkBad := bytesOf #[6, 1, 0, 2, 123, 125, 98, 2] ++ repByte 97 0
  IO.println s!"bad passkey classifySig: {classifySig pkBad 0 pkBad.size == 255}"

def checkZstdAndConvert : IO Unit := do
  -- FSE zero-repeat attack: small compressed block followed by 0xFFs
  let mut z := bytesOf #[0x28, 0xB5, 0x2F, 0xFD, 0x20, 0x40, 0x15, 0x00, 0x00, 0x00, 0x01, 0x01, 0x40, 0x00]
  for _ in [0:128] do
    z := z.push 0xFF
  let (_, zerr) := Zstd.decompressAtMost z 4096
  IO.println s!"zstd fse zero-repeat refused: {zerr != ""}"
  -- contentSignatures on empty span inside non-empty buffer
  let buf := bytesOf #[0, 0, 0, 0, 0, 0]
  let cs := contentSignatures buf ⟨0, 0⟩
  IO.println s!"convert empty contents span refused: {!cs.ok}"

def checkZkLoginHelpers : IO Unit := do
  let (f1, _) := ZkLogin.hashAscii (bytesOf #[0xC3]) 16
  let (f2, _) := ZkLogin.poseidonMerkle #[bytesOf #[1, 2, 3]]
  IO.println s!"hashAscii truncated utf8 refused: {!f1.isNone}"
  IO.println s!"poseidonMerkle short input refused: {!f2.isNone}"

def checkTlsKeyUpdate : IO Unit := do
  let c0 : Tls13.Conn := { Tls13.start "example.com" (repByte 32 1) (repByte 32 2) (repByte 32 3) with
    state := Tls13.stConnected, suite := Tls13.suiteChaCha,
    rd := Tls13.Dir.ofSecret Tls13.suiteChaCha (repByte 32 4),
    wr := Tls13.Dir.ofSecret Tls13.suiteChaCha (repByte 32 5) }
  let ku := bytesOf #[24, 0, 0, 1, 0]
  let c1 := Tls13.onHandshakeData c0 (ku ++ ku)
  IO.println s!"tls coalesced KeyUpdate refused: {c1.state == Tls13.stFailed}"

def main : IO Unit := do
  checkVecInline
  checkFollowEpochRegression
  checkTipSearchBound
  checkBundleGuards
  checkCompareSets
  checkSigClassify
  checkZstdAndConvert
  checkZkLoginHelpers
  checkTlsKeyUpdate
