import Crypto.Blake2b
import Crypto.Sha256
import Crypto.Bls12381
import Crypto.Crc32c
import Crypto.ChaChaPoly
import Encoding.Hex

/-!
# `kernels`: the hashes and byte scans that verification leans on, timed

    build/leanc-host --target arm64-macos -I rt -I lib -o build/kernels tools/bench/Kernels.lean && build/kernels
    build/leanc-host --target wasm32 [--simd] -I rt -I lib -o build/kernels.wasm tools/bench/Kernels.lean
    node tests/wasm/run.mjs build/kernels.wasm

Each line is one measurement and a check value that must be the same on every target and build.

* `sha256-1m`, `blake2b-1m`: one 1 MiB message, hashed 64 times (its first byte changed each time).
* `sha256-many`, `blake2b-many`: 4096 messages of 300 bytes (about what a transaction's digest
  covers), hashed 32 times.
* `zerorun-1m`, `plainrun-1m`, `sameat-1m`: `Fast.zeroRun`, `Fast.plainRun` and `Fast.sameAt` over
  1 MiB, 1024 times.
* `fp-mul`, `fp-sqr`: a chain of a million BLS12-381 base-field Montgomery products (squares).
* `fp-pow`: `Fp.pow` with the square root's exponent `(p - 3)/4`, 2000 times in a chain.
* `fp2-mul`, `fp2-sqr`, `fp12-mul`, `fp12-sqr`, `fp12-cyc` (`cyclotomicSqr`), `fp12-line` (`mulByLine`):
  chains of tower products.
* `pairing`: a whole pairing of the two generators (Miller loop and final exponentiation), 40 times.
* Each tower line is the best of three runs.
* `crc32c-1m`: `Crc32c.updateSliceSoft` (on wasm32 the kernel) over 1 MiB, 64 times; `crc32c-1m-lean`:
  the same loop as Lean code under another name (what wasm32 ran before the kernel).
-/

def noise (n : Nat) (seed : UInt64) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := seed
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    out := out.push (x >>> 24).toUInt8
  return out

def rate (name : String) (ns : Nat) (bytes : Nat) (check : String) : IO Unit := do
  let mbps := bytes * 1000 / (if ns == 0 then 1 else ns)
  IO.println s!"{name}: {mbps} MB/s ({bytes} bytes in {ns / 1000000} ms)  [{check}]"

def h (sha : Bool) (m : ByteArray) : ByteArray := if sha then Sha256.hash m else Blake2b.hash256 m

def benchHash (name : String) (sha : Bool) (big : ByteArray) (msgs : Array ByteArray) : IO Unit := do
  let reps := 64
  let mut c := ""
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    let d := h sha (big.set! 0 i.toUInt8)
    c := Hex.encode (d.extract 0 6)
  let t1 ← IO.monoNanosNow
  rate s!"{name}-1m" (t1 - t0) (reps * big.size) c
  let reps := 32
  let mut acc : UInt64 := 0
  let t0 ← IO.monoNanosNow
  for _ in [0:reps] do
    for m in msgs do
      acc := acc + Fast.le64 (h sha m) 0
  let t1 ← IO.monoNanosNow
  rate s!"{name}-many" (t1 - t0) (reps * msgs.size * 300) s!"{acc}"

def crcLean (crc0 : UInt32) (b : ByteArray) (off len : Nat) : UInt32 := Id.run do
  let mut crc := crc0
  let stop := if off + len <= b.size then off + len else b.size
  let mut i := off
  while i < stop do
    let idx := ((crc ^^^ b[i]!.toUInt32) &&& 0xFF).toNat
    crc := Crc32c.table0[idx]! ^^^ (crc >>> 8)
    i := i + 1
  return crc

def benchCrc (big : ByteArray) : IO Unit := do
  let reps := 64
  let mut c : UInt32 := 0xFFFFFFFF
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    c := Crc32c.updateSliceSoft c big (i % 8) (big.size - 8)
  let t1 ← IO.monoNanosNow
  rate "crc32c-1m" (t1 - t0) (reps * (big.size - 8)) s!"{c}"
  let mut c : UInt32 := 0xFFFFFFFF
  let t0 ← IO.monoNanosNow
  for i in [0:reps / 8] do
    c := crcLean c big (i % 8) (big.size - 8)
  let t1 ← IO.monoNanosNow
  rate "crc32c-1m-lean" (t1 - t0) (reps / 8 * (big.size - 8)) s!"{c}"

def benchScans : IO Unit := do
  let n := 1048576
  let zeros := Fast.zeroed n n
  let mut plain := noise n 0x1234
  for i in [0:n] do
    plain := plain.set! i (plain[i]! ||| 1)
  let reps := 1024
  let mut acc := 0
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    acc := acc + Fast.zeroRun zeros (i % 8) n
  let t1 ← IO.monoNanosNow
  rate "zerorun-1m" (t1 - t0) (reps * n) s!"{acc}"
  let mut acc := 0
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    acc := acc + Fast.plainRun plain (i % 8) n
  let t1 ← IO.monoNanosNow
  rate "plainrun-1m" (t1 - t0) (reps * n) s!"{acc}"
  let copy := plain.extract 0 n
  let mut same := 0
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    if Fast.sameAt plain (i % 8) copy (i % 8) (n - 8) then
      same := same + 1
  let t1 ← IO.monoNanosNow
  rate "sameat-1m" (t1 - t0) (reps * n) s!"{same}/{reps}"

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

def benchFp : IO Unit := do
  let x := Bls.Fp.ofNat 0x123456789
  let y := Bls.Fp.ofNat 0xFEDCBA987
  let n := 1000000
  let t0 ← IO.monoNanosNow
  let r := fpChain x y n
  let c := Hex.encode ((Bls.Fp.toBytes r).extract 40 48)
  let t1 ← IO.monoNanosNow
  IO.println s!"fp-mul: {(t1 - t0) / n} ns each ({n} in {(t1 - t0) / 1000000} ms)  [{c}]"
  let t0 ← IO.monoNanosNow
  let r := fpSqrChain x n
  let c := Hex.encode ((Bls.Fp.toBytes r).extract 40 48)
  let t1 ← IO.monoNanosNow
  IO.println s!"fp-sqr: {(t1 - t0) / n} ns each ({n} in {(t1 - t0) / 1000000} ms)  [{c}]"

def timed (name : String) (n : Nat) (check : String) (t0 t1 : Nat) : IO Unit :=
  IO.println s!"{name}: {(t1 - t0) / n} ns each ({n} in {(t1 - t0) / 1000000} ms)  [{check}]"

def fp12Of (x : Bls.Fp) : Bls.Fp12 := Id.run do
  let mut v : Array Bls.Fp := #[]
  let mut y := x
  for _ in [0:12] do
    y := Bls.Fp.add (Bls.Fp.sqr y) Bls.Fp.one
    v := v.push y
  return ⟨⟨⟨v[0]!, v[1]!⟩, ⟨v[2]!, v[3]!⟩, ⟨v[4]!, v[5]!⟩⟩, ⟨⟨v[6]!, v[7]!⟩, ⟨v[8]!, v[9]!⟩, ⟨v[10]!, v[11]!⟩⟩⟩

def fp12Check (a : Bls.Fp12) : String := Hex.encode ((Bls.Fp.toBytes a.c1.c2.c1).extract 40 48)

/-- The tower and the pairing: `Fp.pow` with the square root's exponent, chains of Fp2 and Fp12
products and squares, and a whole pairing (Miller loop and final exponentiation); each the best of
three runs (the first also warms the engine up). -/
def benchTower : IO Unit := do
  let x := Bls.Fp.ofNat 0x123456789
  let mut best := 0
  let mut r := x
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    r := x
    for _ in [0:2000] do
      r := Bls.Fp.add (Bls.Fp.pow r Bls.Fp.pMinus3Div4) Bls.Fp.one
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "fp-pow" 2000 (Hex.encode ((Bls.Fp.toBytes r).extract 40 48)) 0 best
  let a : Bls.Fp2 := ⟨Bls.Fp.ofNat 0x1234567, Bls.Fp.ofNat 0x89ABCDEF⟩
  let b : Bls.Fp2 := ⟨Bls.Fp.ofNat 0x7654321, Bls.Fp.ofNat 0xFEDCBA98⟩
  let mut c := a
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    c := a
    for _ in [0:500000] do
      c := Bls.Fp2.mul c b
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "fp2-mul" 500000 (Hex.encode ((Bls.Fp.toBytes c.c1).extract 40 48)) 0 best
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    c := a
    for _ in [0:500000] do
      c := Bls.Fp2.sqr c
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "fp2-sqr" 500000 (Hex.encode ((Bls.Fp.toBytes c.c1).extract 40 48)) 0 best
  let f := fp12Of (Bls.Fp.ofNat 0x5DEECE66D)
  let g := fp12Of (Bls.Fp.ofNat 0xB)
  let n := 20000
  let mut h := f
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    h := f
    for _ in [0:n] do
      h := Bls.Fp12.mul h g
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "fp12-mul" n (fp12Check h) 0 best
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    h := f
    for _ in [0:n] do
      h := Bls.Fp12.sqr h
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "fp12-sqr" n (fp12Check h) 0 best
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    h := f
    for _ in [0:n] do
      h := Bls.Fp12.cyclotomicSqr h
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "fp12-cyc" n (fp12Check h) 0 best
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    h := f
    for _ in [0:n] do
      h := Bls.Fp12.mulByLine h g.c0.c0 g.c0.c1 g.c1.c1
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "fp12-line" n (fp12Check h) 0 best
  let mut e := Bls.Fp12.one
  for k in [0:3] do
    let t0 ← IO.monoNanosNow
    e := Bls.Fp12.one
    for _ in [0:40] do
      e := Bls.Fp12.mul e (Bls.pairing Bls.G1A.generator Bls.G2A.generator)
    let t1 ← IO.monoNanosNow
    if k == 0 || t1 - t0 < best then best := t1 - t0
  timed "pairing" 40 (fp12Check e) 0 best

def benchChaCha20 (big : ByteArray) : IO Unit := do
  let key := ChaChaPoly.keyWords (noise 32 0xCAFEBABE)
  let nonce := noise 12 0xDEADBEEF
  let reps := 32
  let mut c := ""
  let t0 ← IO.monoNanosNow
  for i in [0:reps] do
    let out := ChaChaPoly.xorStream key (1 + i.toUInt32) nonce big
    c := Hex.encode (out.extract 0 6)
  let t1 ← IO.monoNanosNow
  rate "chacha20-1m" (t1 - t0) (reps * big.size) c

def main : IO Unit := do
  let big := noise 1048576 0x9E3779B97F4A7C15
  let mut msgs : Array ByteArray := #[]
  for i in [0:4096] do
    msgs := msgs.push (big.extract (i * 256) (i * 256 + 300))
  benchHash "sha256" true big msgs
  benchHash "blake2b" false big msgs
  benchCrc big
  benchChaCha20 big
  benchScans
  benchFp
  benchTower
