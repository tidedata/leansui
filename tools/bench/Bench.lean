import Sui.VerifyBls
import Crypto.Bls12381
import Crypto.Blake2b
import Crypto.Sha512
import Crypto.Ed25519
import Crypto.Crc32c
import Crypto.AesGcm
import Encoding.Hex
import Sui.Bundle
import Sui.Exec
import Move.Vm

/-!
# `bench`: the crypto that verifying mainnet costs, timed

The same program under both compilers:

    build/leanc-host --target arm64-macos -I rt -I lib -o build/bench tools/bench/Bench.lean && build/bench
    lake build bench && .lake/build/bin/bench        # official Lean (clang -O3)

Run from the repository root (it reads `tests/fixtures`). Each line is one measurement and a
check value that must be the same under both compilers: a verdict, or digest bytes.

* `fp-mul`, `fp-sqr`: a chain of BLS12-381 base-field Montgomery products (each waits for the last).
* `bls-cert`: checkpoint 342451161's certificate under epoch 1304's committee (read from the
  end-of-epoch checkpoint 342451160): the signers' aggregate key, hashing the message to G1 and
  the two-pairing check, as the follower does it once per checkpoint.
* `blake2b-1m`: BLAKE2b-256 of a 1 MiB message; `blake2b-many`: `hash256Many` over 4096
  messages of 300 bytes (about what a transaction's digest covers).
* `sha512-1m`: SHA-512 of 1 MiB.
* `ed25519`: 300 signatures made and checked, each over a different message.
* `crc32c-1m-sw`, `crc32c-1m-hw`: CRC-32C of 1 MiB, the portable table and `Crc32c.hash` (the
  processor's CRC instructions where it has them).
* `aesgcm-64k-*`, `aesgcm-1m-*`: AES-128-GCM encryption, portable and `AesGcm.encrypt` (AES and
  PMULL instructions where the processor has them).
* `move-replay-9769`: checkpoint 9769 (the end of epoch 0: its `ChangeEpoch` runs the system
  packages from the genesis checkpoint in `data/epochs/mainnet.epochs` through the Move VM) replayed
  and its effects and objects checked byte-for-byte, as `leansui replay` does.
* `move-loop`: the interpreter alone: genesis `0x1::vector::reverse<u64>` on a vector of 2^20
  numbers (a `while` loop of about 17 bytecodes per swap), timed and counted by the gas meter.
-/

open Sui

/-- `n` bytes with nothing regular about them. -/
def noise (n : Nat) (seed : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := seed
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    out := out.push (x >>> 24).toUInt8
  return out

def report (name : String) (ns : Nat) (n : Nat) (unit : String) (check : String) : IO Unit := do
  let per := ns / (if n == 0 then 1 else n)
  if unit == "ns" then
    IO.println s!"{name}: {per} ns each ({n} in {ns / 1000000} ms)  [{check}]"
  else
    IO.println s!"{name}: {per / 1000} us each ({n} in {ns / 1000000} ms)  [{check}]"

def rate (name : String) (ns : Nat) (bytes : Nat) (check : String) : IO Unit := do
  let mbps := bytes * 1000 / (if ns == 0 then 1 else ns)
  IO.println s!"{name}: {mbps} MB/s ({bytes} bytes in {ns / 1000000} ms)  [{check}]"

def rateWithRatio (name : String) (ns : Nat) (bytes : Nat) (baseMbps : Nat) (check : String) : IO Unit := do
  let mbps := bytes * 1000 / (if ns == 0 then 1 else ns)
  let x10 := mbps * 10 / (if baseMbps == 0 then 1 else baseMbps)
  IO.println s!"{name}: {mbps} MB/s ({x10 / 10}.{x10 % 10}x) ({bytes} bytes in {ns / 1000000} ms)  [{check}]"

def hexU32 (v : UInt32) : String :=
  Hex.encode (Fast.push32 ByteArray.empty v.toUInt64)

def fpChain (x0 y : Bls.Fp) (n : Nat) : Bls.Fp := Id.run do
  let mut x := x0
  for _ in [0:n] do
    x := Bls.Fp.mul x y
  return x

def fpSqrChain (x0 : Bls.Fp) (n : Nat) : Bls.Fp := Id.run do
  let mut x := x0
  for _ in [0:n] do
    x := Bls.Fp.sqr x
  return x

def fpHex (a : Bls.Fp) : String := Hex.encode ((Bls.Fp.toBytes a).extract 40 48)

def benchFp (k : UInt64) : IO Unit := do
  let x := Bls.Fp.ofNat (0x123456789 + k)
  let y := Bls.Fp.ofNat 0xFEDCBA987
  let n := 1000000
  let t0 ← IO.monoNanosNow
  let r := fpChain x y n
  let c := fpHex r
  let t1 ← IO.monoNanosNow
  report "fp-mul" (t1 - t0) n "ns" c
  let t0 ← IO.monoNanosNow
  let r := fpSqrChain x n
  let c := fpHex r
  let t1 ← IO.monoNanosNow
  report "fp-sqr" (t1 - t0) n "ns" c

def benchBls : IO Unit := do
  let e ← IO.FS.readBinFile "tests/fixtures/chk/342451160.chk"
  let committee := (Committee.ofSummary e (Summary.parse e (index e).idx.summary)).committee
  let blob ← IO.FS.readBinFile "tests/fixtures/chk/342451161.chk"
  let ix := (index blob).idx
  match prepare committee with
  | none => IO.println "bls-cert: the committee does not decode"
  | some p =>
    let n := 20
    let mut ok := 0
    let t0 ← IO.monoNanosNow
    for _ in [0:n] do
      if (blsCheck p blob ix).valid then
        ok := ok + 1
    let t1 ← IO.monoNanosNow
    report "bls-cert" (t1 - t0) n "us" s!"{ok}/{n} valid, {committee.keys.size} members"

def benchBlake2b : IO Unit := do
  let big := noise 1048576 0x9E3779B97F4A7C15
  let reps := 16
  let mut c := ""
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    let d := Blake2b.hash256 (big.set! 0 i.toUInt8)
    c := Hex.encode (d.extract 0 6)
  let t1 ← IO.monoNanosNow
  rate "blake2b-1m" (t1 - t0) (reps * big.size) c
  let mut msgs : Array ByteArray := #[]
  for i in [0:4096] do
    msgs := msgs.push (big.extract (i * 256) (i * 256 + 300))
  let reps := 8
  let mut acc : UInt64 := 0
  let t0 ← IO.monoNanosNow
  for _ in [0:reps] do
    let ds := Blake2b.hash256Many msgs
    for d in ds do
      acc := acc + Fast.le64 d 0
  let t1 ← IO.monoNanosNow
  rate "blake2b-many" (t1 - t0) (reps * 4096 * 300) s!"{acc}"

def benchSha512 : IO Unit := do
  let big := noise 1048576 0x0123456789ABCDEF
  let reps := 8
  let mut c := ""
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    let d := Sha512.hash (big.set! 0 i.toUInt8)
    c := Hex.encode (d.extract 0 6)
  let t1 ← IO.monoNanosNow
  rate "sha512-1m" (t1 - t0) (reps * big.size) c

def benchEd25519 : IO Unit := do
  let n := 300
  let seeds := noise (32 * n) 0x5555AAAA3333CCCC
  let msgs := noise (64 * n) 0x0F0F0F0FF0F0F0F0
  let mut ok := 0
  let mut acc : UInt64 := 0
  let t0 ← IO.monoNanosNow
  for i in [0:n] do
    let seed := seeds.extract (32 * i) (32 * i + 32)
    let msg := msgs.extract (64 * i) (64 * i + 13 + i % 50)
    let pk := Ed25519.publicKey seed
    let sig := Ed25519.sign seed pk msg
    acc := acc + Fast.le64 sig 0
    if Ed25519.verify pk sig msg then
      ok := ok + 1
  let t1 ← IO.monoNanosNow
  report "ed25519" (t1 - t0) n "us" s!"{ok}/{n} valid, {acc}"

def benchCrc32c : IO Unit := do
  let mut buf := noise 1048576 0xCAFEBABE12345678
  let n := buf.size
  let chkSw := Crc32c.hashSoft buf
  let chkHw := Crc32c.hash buf
  let ok := chkSw == chkHw
  let repsSw := 16
  let mut accSw : UInt32 := 0
  let t0 ← IO.monoNanosNow
  for i in [0:repsSw] do
    buf := buf.set! 0 i.toUInt8
    accSw := accSw + Crc32c.hashSoft buf
  let t1 ← IO.monoNanosNow
  let nsSw := t1 - t0
  let swMbps := (repsSw * n) * 1000 / (if nsSw == 0 then 1 else nsSw)
  rate "crc32c-1m-sw" nsSw (repsSw * n) s!"{hexU32 accSw}"
  let repsHw := if Fast.a64 && Fast.crc32 then 512 else 16
  let mut accHw : UInt32 := 0
  let t0 ← IO.monoNanosNow
  for i in [0:repsHw] do
    buf := buf.set! 0 i.toUInt8
    accHw := accHw + Crc32c.hash buf
  let t1 ← IO.monoNanosNow
  rateWithRatio "crc32c-1m-hw" (t1 - t0) (repsHw * n) swMbps s!"{hexU32 chkHw} eq={ok} acc={hexU32 accHw}"

def benchAesGcmSize (label : String) (sz repsSw repsHw : Nat) : IO Unit := do
  let key := AesGcm.Key.init (noise 16 0x1122334455667788)
  let mut iv := noise 12 0x8877665544332211
  let aad := noise 13 0xABCDEF0123456789
  let pt := noise sz 0x3141592653589793
  let chkSw := AesGcm.encryptSoft key iv aad pt
  let chkHw := AesGcm.encrypt key iv aad pt
  let ok := chkSw.size == chkHw.size && Fast.sameAt chkSw 0 chkHw 0 chkSw.size
  let mut tagSw := ""
  let t0 ← IO.monoNanosNow
  for i in [0:repsSw] do
    iv := iv.set! 11 i.toUInt8
    let ct := AesGcm.encryptSoft key iv aad pt
    tagSw := Hex.encode (ct.extract (ct.size - 16) ct.size)
  let t1 ← IO.monoNanosNow
  let nsSw := t1 - t0
  let swMbps := (repsSw * sz) * 1000 / (if nsSw == 0 then 1 else nsSw)
  rate s!"{label}-sw" nsSw (repsSw * sz) tagSw
  let mut tagHw := ""
  let t0 ← IO.monoNanosNow
  for i in [0:repsHw] do
    iv := iv.set! 11 i.toUInt8
    let ct := AesGcm.encrypt key iv aad pt
    tagHw := Hex.encode (ct.extract (ct.size - 16) ct.size)
  let t1 ← IO.monoNanosNow
  rateWithRatio s!"{label}-hw" (t1 - t0) (repsHw * sz) swMbps s!"{tagHw} eq={ok}"

def benchAesGcm : IO Unit := do
  let hw := Fast.a64 && Fast.aes && Fast.pmull
  benchAesGcmSize "aesgcm-64k" 65536 32 (if hw then 2048 else 32)
  benchAesGcmSize "aesgcm-1m" 1048576 4 (if hw then 128 else 4)

def benchMoveReplay : IO Unit := do
  let bundle ← IO.FS.readBinFile "data/epochs/mainnet.epochs"
  let bd := Bundle.parse bundle
  if bd.err != "" || bd.genesis.len == 0 then
    IO.println s!"move-replay-9769: no genesis checkpoint in the epoch bundle ({bd.err})"
    return
  let pkgs := Exec.PackageCache.loadFromCheckpoint Exec.PackageCache.empty (bd.genesis.bytes bd.data)
  let blob ← IO.FS.readBinFile "tests/fixtures/chk/9769.chk"
  -- epoch 0 runs protocol version 4 (as `leansui replay` infers it), reference gas price 1000
  let env : Exec.ReplayEnv := ⟨4, 0, 0, 1000, pkgs, Exec.ObjectTable.empty⟩
  let n := 5
  let mut matched := 0
  let mut executed := 0
  let t0 ← IO.monoNanosNow
  for _ in [0:n] do
    let rep := Exec.replayCheckpoint env blob
    matched := matched + rep.matched
    executed := executed + rep.executed
  let t1 ← IO.monoNanosNow
  report "move-replay-9769" (t1 - t0) n "us" s!"{matched}/{executed} matched"

/-- `sess.run` as an IO action of its own, so its cost falls between the two clock readings under both
compilers (a pure `let` between them may be moved past the second one by the official compiler). -/
@[noinline] def runSession (sess : Move.Vm.Session) (fnId : Nat) (arg : Move.Value.Value) : IO Move.Vm.RunResult :=
  pure (sess.run fnId #[Move.Loader.rtU64] #[arg])

/-- One run of `0x1::vector::reverse<u64>` over `arg`: (instructions, nanoseconds, check). -/
def moveLoopOnce (loader : Move.Loader.Loader) (rootPid fnId pv : Nat) (vecTy : Move.Loader.RuntimeType)
    (arg : ByteArray) : IO (UInt64 × Nat × String) := do
  match Move.Loader.deserializeArg loader Move.Value.Heap.empty vecTy arg with
  | none => return (0, 0, "the argument does not deserialize")
  | some hv =>
    let rr := hv.heap.allocRoot hv.val
    let meter := Move.Gas.GasMeter.init (Sui.Protocol.gasConfig pv).gasModelVersion 50000000000 1
    let sess := Move.Vm.Session.init loader rootPid (Move.Vm.ExecConfig.fromProtocol pv) meter rr.heap
      (Move.Natives.NativeEnv.fromProtocol pv)
    let t0 ← IO.monoNanosNow
    let res ← runSession sess fnId (Move.Value.Value.mkRefRoot rr.idx)
    let t1 ← IO.monoNanosNow
    let ins := res.session.meter.instructionsExecuted
    let ok := match res.outcome with
      | .ok _ => true
      | _ => false
    -- after reversing, the first number is 2^20 - 1 and the last 0
    let out := Move.Loader.serializeValue loader res.session.heap vecTy res.session.heap.roots[rr.idx.toNat]!
    let check := match out with
      | some b => s!"ok={ok} first={Fast.le64 b 3} last={Fast.le64 b (b.size - 8)}"
      | none => s!"ok={ok} no result"
    return (ins, t1 - t0, check)

def benchMoveLoop : IO Unit := do
  let bundle ← IO.FS.readBinFile "data/epochs/mainnet.epochs"
  let bd := Bundle.parse bundle
  if bd.err != "" || bd.genesis.len == 0 then
    IO.println s!"move-loop: no genesis checkpoint in the epoch bundle ({bd.err})"
    return
  let pkgs := Exec.PackageCache.loadFromCheckpoint Exec.PackageCache.empty (bd.genesis.bytes bd.data)
  let pv : Nat := 141
  let addr1 := (Fast.zeroed 31 32).push 1
  let l0 := Move.Loader.Loader.init (Sui.Protocol.binaryConfig pv none) true true
  let (loader, okLoad) := Exec.loadPackageClosure l0 pkgs 0 #[addr1] #[]
  match loader.findValidPackageId addr1 with
  | none => IO.println s!"move-loop: 0x1 did not load ({okLoad})"
  | some rootPid =>
    match loader.resolveFunction rootPid addr1 "vector" "reverse" with
    | none => IO.println "move-loop: no 0x1::vector::reverse"
    | some fnId =>
      let n := 1048576
      let mut arg := Bcs.putUleb ByteArray.empty n
      for i in [0:n] do
        arg := Fast.push64 arg i.toUInt64
      let vecTy : Move.Loader.RuntimeType := #[⟨Move.Loader.RTTag.vector, 0, 1⟩, ⟨Move.Loader.RTTag.u64, 0, 0⟩]
      let reps := 3
      let mut ins : UInt64 := 0
      let mut ns := 0
      let mut check := ""
      for _ in [0:reps] do
        let (i1, ns1, c1) ← moveLoopOnce loader rootPid fnId pv vecTy arg
        ins := ins + i1
        ns := ns + ns1
        check := c1
      let mips := ins.toNat * 1000 / (if ns == 0 then 1 else ns)
      IO.println s!"move-loop: {mips} M instructions/s ({ins} in {ns / 1000000} ms, {reps} runs)  [{check}]"

def main : IO Unit := do
  -- the first run warms the processor up (its clock rises over the first tens of milliseconds); a
  -- different input each time, or the official compiler computes the second (a closed term) only once
  benchFp 0
  benchFp 1
  benchBls
  benchBlake2b
  benchSha512
  benchEd25519
  benchCrc32c
  benchAesGcm
  benchMoveReplay
  benchMoveLoop
