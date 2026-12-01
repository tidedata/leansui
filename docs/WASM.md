# leanc on WebAssembly (`wasm32`)

`leanc --target wasm32` compiles Lean 4 directly into a standalone WebAssembly
1.0 (+ bulk-memory) `.wasm` binary module with zero external toolchain
dependencies (no LLVM, Emscripten, `wasm-ld`, or WASI libc).

The wasm32 backend adds no line to the native backends (`x86_64-linux`,
`x86_64-macos`, `arm64-macos`, `arm64-linux`): `leanc/gen.c`, `leanc/gen_a64.c`,
`leanc/obj_a64.c` and `leanc/obj_x64_macho.c` are the hardware work's alone
(the AArch64 CRC-32C/AES/PMULL kernels and 32-bit `ldar`/`stlr` of
2026-11-29 changed `gen.c` and `gen_a64.c`; see "Merged with the hardware
paths" below). After the two were merged, the merged compiler and the
hardware-only compiler emit byte-identical executables from the same sources:
24 of them (`client/Main.lean`, `hw_crypto`, `net_transport`, `bls12381`,
`sui_verify`, `sui_exec_parallel`, for each of the 4 native targets) `cmp`
equal.

## The split

The front end (lexer, parser, elaborator, reachability, ownership/liveness
analysis in `live.c`) is shared across all targets. The wasm32 back end lives
in three files plus its Lean runtime:

| file | LOC | what |
|---|---:|---|
| `leanc/wasm.h` | 62 | WebAssembly module IR types and binary encoding helpers |
| `leanc/obj_wasm.c` | 211 | Freestanding `.wasm` binary writer (Type, Import, Function, Table, Memory, Export, Element, Code, Data sections; optional `env.memory` + `env.shm` multi-memory import; `name` section with `--names`) |
| `leanc/gen_wasm.c` | 5,343 | Full IR walk, RC/borrowing/in-place mutation, structured control flow, on-demand `env.shm` `0xFE` atomics & `Sys.fork` continuations, scalar + SIMD128 intrinsic kernels |
| `rt/Wasm.lean` | 526 | Linear-memory `mmap` (`memory.grow`), on-demand `env.*` host I/O (FS, sockets, DNS, pipes, workers), `env.shm` futex/atomics, linear-buffer helpers |
| `client/VerifyWasm.lean` | 424 | Browser/worker verification module compiled to `build/leanverify.wasm` |
| `tests/wasm/*.mjs` | 1,624 | Node host runtime (`host_env.mjs`, `io_broker.mjs`, `worker_fork.mjs`, `run.mjs`) + verification tests (`test_leanverify.mjs`, `test_parallel_replay.mjs`, `test_pool.mjs`, `test_facts.mjs`) |
| `tools/wasm/*.mjs` | 558 | Feature detection, the worker pool and its shared ring, the worker, the Node bench (and `bench.html` for browsers) |

### Compiler flags for wasm32

- `--target wasm32`: emit a `.wasm` binary instead of ELF/Mach-O.
- `--export [alias=]Func`: mark a Lean function as reachable and export it
  from the `.wasm` module under `alias` (or the unqualified basename of `Func`
  when `alias=` is omitted). Multiple `--export` flags are supported.
- `--simd`: use the SIMD128 kernels where they measured faster than the scalar ones (the BLS12-381
  products two at a time and the tower kept in limbs, the 4-lane ChaCha20 keystream kernel, the
  SHA-256 message schedule, the byte scans `memeq`, `zeroRun`, `plainRun`); the module then
  validates only on engines with SIMD128. `make build/leanverify-simd.wasm` and
  `make build/leansui-simd.wasm` build this way. Without it the output uses no instruction outside
  WebAssembly 1.0 + bulk memory (plus threads/atomics only when `Sys.mmapShared` / `Sys.fork` is
  reachable).
- `--kernel K=FORM` (up to 16): build kernel `K` in another of its forms, so that a measurement in
  "SIMD128" below can be repeated: `blake2b=loop4|loop1|loop2|loop3|loop6|loop12|mem|mem-fence|
  mem-rotxor|mem-plain|locals|simd`, `sha256=scalar|simd`, `chacha20=simd4|scalar`, `fpmul=rows-abc|
  rows|rows-[abpc]...|words32|cols|cols-pt|cols-b|cols-bm`, `fp2=single|pairs|fused`,
  `montl=chain|locals|amem|amem-chain`, `tower=words|lt`, `ltmul=three|three-amem|two|one`. Each form
  computes the same thing (`tests/kernels.lean` passes with any); the default is the first one
  listed, except that `--simd` makes it `sha256=simd`, `chacha20=simd4`, `fp2=fused` and `tower=lt`
  (`blake2b=simd`, `sha256=simd`, `chacha20=simd4`, `fp2=pairs` and `fp2=fused` need `--simd`;
  `ltmul` matters only with it). A wasm32-only flag.
- `--names`: add a `name` section (Lean function names, `sub_mont381`, `drop.Bls.Fp2`, ...), so that
  `node --cpu-prof` and browser profilers name wasm frames. No effect on the code.
- `_start` and `memory` are always exported. `_start` runs module-level `init`
  (global `def`s) and `main`. When a consumer calls exported entrypoints
  directly (such as `build/leanverify.wasm`), module globals are initialized
  lazily on first entry (`init` is idempotent).

## Value and linear memory model

- **Values**: every Lean value (scalar or heap pointer) is represented internally
  as a Wasm `i64`. Heap pointers are 32-bit unsigned byte offsets into linear
  memory, zero-extended in `i64` and narrowed via `i32.wrap_i64` on load/store
  (with `align=0`, so unaligned 64-bit loads/stores in BCS/crypto code are legal
  and trap-free).
- **Object layout**: identical to native 64-bit targets (`+0` refcount, `+8`
  tag/size, `+16` capacity/field0, `+24` inline bytes/elements). All of
  `rt/Rt.lean` (bump allocator, size-class free lists, refcounting, copy-on-write
  `ByteArray`/`Array` mutation) works unchanged.
- **Exports**: JS-facing exported wrappers automatically marshal Wasm ABI types:
  `UInt8`/`UInt16`/`UInt32`/`Bool`/`Char`/enums are exported as Wasm `i32`;
  `UInt64`/`Nat`/heap values as Wasm `i64`; `Unit` as void.
- **Structured control flow**: `leanc`'s IR (`E_IF`, `E_LOOP`, `E_BLOCK`,
  `E_MATCH`, `E_BREAK`, `E_CONT`, `E_RET`) is already structured and maps
  directly onto Wasm `block` / `loop` / `if` / `br` / `br_if` / `return` with no
  relooper.
- **Indirect calls**: `IN_CALL` (closures/function pointers) emits an optional
  `funcref` table populated only for functions whose address is taken, invoked
  via `call_indirect`.
- **Linear memory map**:

| Address range | Purpose |
|---|---|
| `0x0000 .. 0x0FFF` | 4 KiB null guard zone (never allocated) |
| `0x1000 .. 0x1FFF` | Runtime page (`Rt.page 0 = 0x1000`): `Rt` free lists (`+0x100 .. +0x3FF`), `+0x20` `wasmBrk`, `+0x28` `wasmEnd`, `+0x30` `VerifyWasm.outPtr`, `+0x38` `VerifyWasm.outLen`; kernel scratch, live only during a kernel's call: `+0x400 .. +0xB3F` the `Fp` kernels' operands, `Fp.pow`'s table and accumulators, SHA-256's `W[t] + K[t]` (`--simd`); `+0xB40 .. +0xE1F` the two-lane products' limbs and operands, `+0xD00 .. +0xDBF` the fused `Fp2` operations' four `Fp` temporaries; `+0xF00 .. +0xF7F` BLAKE2b's zero-padded last block |
| `0x2000 .. data_base` | Zero-initialized BSS globals and runtime tables, then (64-byte aligned) the tower kernels' slots (24 KiB of 48-byte `Fp`s) and the limb tower's (640 bytes of packed operands, 192 slots of 112 bytes) |
| `data_base ..` | 64-byte aligned active Data segment (immortal string/byte/struct literals) |
| `init_pages * 64 KiB ..` | Dynamic heap grown on demand via `memory.grow` (spec-guaranteed zeroed pages) |

### Intrinsic kernels in `gen_wasm.c`

Because wasm32 has no 64×64→128-bit multiply instruction or x86/NEON SIMD
intrinsics, `gen_wasm.c` provides target-native lowerings where they matter:

- **Bulk memory**: `memory.copy` and `memory.fill` for `Mem.copy`, `Mem.zero`,
  and array copies; forward-overlap `copy` handled cleanly.
- **Fast byte/word scans**: `memeq`, `zerorun`, `plainrun` (8 bytes a step; with `--simd`, 32 bytes
  a step: two `v128.load`s, `v128.or` + `v128.any_true` for the zero run, `i8x16.min_u` +
  `i8x16.all_true` for the run of non-zero bytes, `v128.xor` + `v128.any_true` for equality), and
  `mulhi` (exact 32-bit partial-product 64×64→128 high half).
- **SHA-256 (`sub_sha256`)**: the compression function over whole blocks, in `i32` locals, the
  big-endian words read as `i32.load` and a byte swap of two rotations. `Sha256.blocks` reaches it on
  wasm32 (see "wasm32-only builtins" below). With `--simd` the message schedule is computed four
  words at a time in `i32x4` (the byte swap one `i8x16.shuffle`), a group ahead of the rounds that use
  it, and stored with K added in the runtime page; the 64 rounds stay scalar.
- **BLAKE2b (`sub_blake2b`)**: `Blake2b.absorbPortable` whole: every block but the last as it lies, the
  last zero-padded in the runtime page; the 16 working words are locals, the message words read from
  the block where they are used through a table of offsets (the twelve rounds as three turns of a loop
  over four), the rotations `i64.rotr`. Scalar in both builds (see "SIMD128").
- **CRC-32C (`sub_crc32c`)**: `Crc32c.updateSliceSoft` (the portable path every non-AArch64 target
  takes) eight bytes a step through eight 256-word tables (slicing by 8), the rest a byte at a time.
  Scalar in both builds: wasm has no CRC instruction and SIMD128 no carry-less multiply.
- **ChaCha20 (`sub_chacha20`)**: `ChaChaPoly.xorStream` whole: with `--simd` (`chacha20=simd4`),
  four 64-byte blocks (256 bytes) per iteration across sixteen `i32x4` state vectors, byte-shuffle
  rotations (`i8x16.shuffle`) for the 16- and 8-bit quarter-round rotates, 4×4 `v128` matrix
  transpose and direct XOR against input (`2,236 MB/s`, 2.33× over scalar), followed by a scalar
  `i32` 64-byte loop and `<64`-byte tail with exact 32-bit block-counter wraparound. Without
  `--simd` (or `--kernel chacha20=scalar`), runs the `i32` scalar loop directly (`958 MB/s`).
- **BLS12-381 `Fp` Montgomery multiply (`sub_mont381`)**: thirteen 30-bit limbs (R = 2^(12·30 + 24) =
  2^384, so the answer is the 64-bit CIOS one): the 169 products of `a·b` and the 169 of `m·p` summed
  by column without a carry after each (products are below 2^60), one pass of carries side by side
  after row 6 to keep every column below 2^64, a branch-free final subtraction. The compiler tracks
  the largest value every column can hold while it writes the kernel (128-bit bounds per column, per
  product and carry), and refuses to emit one that could reach 2^64: moving the carry pass from row 6
  to row 11 stops the build ("column 11 can reach 2^64"), in this kernel, `sub_montl`, the two-lane
  one and the limb tower's. Inputs whose top word
  is not below p's go to the 12-limb 32-bit CIOS kernel (`sub_mont381_any`), which gives
  `Fast.Ref.mulMont381`'s answer for any input. `sub_add381` / `sub_sub381`: carry chains with the
  reduction by a select per word (add) and a mask of the borrow (sub), no branch on the outcome.
- **Fused `Fp2` operations**: `Bls.Fp2.mul` (Karatsuba), `sqr`, `add`, `sub`, `mulByXi` are one inline
  sequence of calls to the three `Fp` kernels, in the order the Lean definitions call them, with the
  intermediate `Fp` values in the runtime page instead of objects of their own: the same bytes as
  the Lean, without 5 to 8 allocations, frees and calls per operation.
- **`Fp.pow` (`sub_fppow`)**: the square root's and the inverse's exponentiations in 4-bit windows, the
  squarings and products in `sub_montl` (R = 2^390, so no final subtraction between steps), a table of
  sixteen powers in the runtime page, one canonical result at the end.
- **The tower (`Bls.Fp6.mul`, `Bls.Fp12.mul`, `.sqr`, `.mulByLine`, `.cyclotomicSqr`)**: each Lean
  definition flattened at compile time into one program of `Fp` operations over slots (the same
  operations in the same order), then emitted one of two ways. Plain build: calls to the `Fp` kernels
  over 48-byte slots (`tower=words`). `--simd`: the limb tower (`tower=lt`): values stay in thirteen
  30-bit limbs in `i64`s from entry to exit, additions and subtractions limb by limb in `i64x2`
  (a subtraction adds a multiple of p that covers the subtrahend's limbs) with no reduction, products
  three at a time (two in the lanes of `i64x2.extmul_low_i32x4_u`, the third in scalar code beside
  them) straight from limbs to limbs, a pass of carries only where a limb could pass 2^36 and a
  reduction below 2p only where a value could pass 40p; every limb's and value's bound is tracked at
  compile time and the kernel is refused if any could overflow. Each output is made canonical once
  (`sub_ltout`).
- **Two-lane products (`--simd`)**: `Fp2.mul` and `Fp2.sqr` are one kernel each (`sub_fp2mul`,
  `sub_fp2sqr`): two of the products in the two lanes of `i64x2`, the third beside them in scalar code.
- **Vector/hash-block intrinsics (`OP_VEC`, `OP_HASHBLOCKS`)**: cleanly fall
  back to the portable Lean `Fast.Ref.*` implementations on wasm32.

#### wasm32-only builtins

`elab.c`'s builtin table has a `wasm` flag (beside `x86` and `a64`): a builtin with it takes the place
of the Lean function of its name only when compiling for wasm32; the native targets compile the Lean
definition as before (and reach their own kernels through `Fast.sha` and friends). Each one computes
exactly what the definition computes; `tests/kernels.lean` checks that on random inputs.

| Lean function | wasm32 | why |
|---|---|---|
| `Sha256.blocks` | `Rt.sha256Blocks` → `sub_sha256` | wasm32 has no `Fast.sha`, so it ran `Fast.Ref.sha256Blocks` (Lean) |
| `Blake2b.absorbPortable` | `OP_WASMK` 1 → `sub_blake2b` | one call per message instead of a generated-Lean `compress` per block |
| `Bls.Fp2.mul`, `.sqr`, `.add`, `.sub`, `.mulByXi` | `OP_WASMK` 2..6 | the fused sequences above |
| `Bls.Fp.pow` | `OP_WASMK` 7 → `sub_fppow` | 4-bit windows over `sub_montl`, no object per step |
| `Bls.Fp6.mul`, `Bls.Fp12.cyclotomicSqr`, `.mulByLine`, `.mul`, `.sqr` | `OP_WASMK` 8..12 | one kernel each (the tower above) instead of a tree of `Fp2` objects |
| `Crc32c.updateSliceSoft` | `OP_WASMK` 13 → `sub_crc32c` | slicing by 8 instead of a table lookup per byte (5.2x) |
| `ChaChaPoly.xorStream` | `OP_WASMK` 14 → `sub_chacha20` | 4-lane SIMD128 (`--simd`, 2,236 MB/s) / scalar `i32` ChaCha20 (958 MB/s) |
| `Dns.resolve` | `Wasm.dnsResolve` | synchronous host IPv4 DNS resolution (`env.dns_resolve`, on-demand) |
| `Rt.argc`, `Rt.argv` | `Wasm.rtArgc`, `Wasm.rtArgv` | CLI argument access via `env.proc_argc` / `env.proc_argv` (on-demand) |

### Merged with the hardware paths (what each new intrinsic does on wasm32)

The hardware work added two kinds of intrinsic to `leanc`. On wasm32 each one is
either lowered by `gen_wasm.c` or compiled as its Lean definition:

| intrinsic (Lean name) | IR | AArch64 | x86-64 | wasm32 |
|---|---|---|---|---|
| `Rt.loadAcquire32` (`leanc_load_acquire32`) | `IN_LOADACQ32` | `ldar w0, [x1]` | `mov eax, [rcx]` | `i64.load32_u` (or `i64.atomic.load32_u` on `env.shm` when `has_shm`) |
| `Rt.storeRelease32` (`leanc_store_release32`) | `IN_STOREREL32` | `stlr w0, [x1]` | `mov [rcx], eax` | `i64.store32` (or `i64.atomic.store32` on `env.shm` when `has_shm`) |
| `Fast.crc32cSlice` | `OP_CRC32C` | `crc32cx`/`w`/`h`/`b` subroutine | Lean (`Fast.Ref.crc32cSlice`) | Lean (its caller's soft path, `Crc32c.updateSliceSoft`, is `sub_crc32c`) |
| `Fast.aes128Block` | `OP_AES128` (1) | `aese`/`aesmc` x 9 + `aese` + `eor` | Lean | Lean |
| `Fast.aes128Ctr` | `OP_AES128` (2) | 4 blocks interleaved, then 1, then tail | Lean | Lean |
| `Fast.ghashBlocks` | `OP_GHASH` | `rbit` + Karatsuba `pmull`/`pmull2` + `0x87` reduction | Lean | Lean |

- The 32-bit and 64-bit acquire/release, CAS, XADD, and XCHG pairs use plain
  Memory 0 loads/stores in single-memory modules (`!has_shm`, such as
  `leanverify.wasm`), and dispatch on pointer bit 31 (`0x80000000`) to real Wasm
  `0xFE` atomic instructions on Memory 1 (`env.shm`) whenever `Sys.mmapShared` or
  `Sys.fork` is reachable.
- `OP_CRC32C`, `OP_AES128` and `OP_GHASH` are AArch64-only builtins, and
  `elab.c` also lists them with `OP_VEC`/`OP_HASHBLOCKS` as builtins wasm32
  never takes: there the calls compile as their Lean definitions. Nothing on
  wasm32 reaches them in practice, because `Crc32c.updateSlice` and
  `AesGcm.*` take the hardware path only when `Fast.a64 && Fast.crc32` (or
  `aes`/`pmull`), and on wasm32 `Fast.a64` is false and `Fast.cpuBits` is 0:
  CRC-32C runs `updateSliceSoft` (on wasm32 the `sub_crc32c` kernel) and AES-GCM
  its portable T-table code. None of the four is reachable from
  `client/VerifyWasm.lean` (the browser module), which neither stores nor
  speaks TLS; AES-GCM and GHASH have no wasm32 kernel (SIMD128 has neither an
  AES round nor a carry-less multiply, and a table AES would add a cache-timing
  leak over a secret key to code that has none today). `tests/hw_crypto.lean` calls the four directly and prints the same
  bytes on wasm32 as on arm64.
- Linux-only kernel-bypass syscalls (`madvise`, `sched_setaffinity`, `bpf`,
  `io_uring_*`, `kqueue`/`kevent`, `AF_XDP` socket options) return `-ENOSYS`
  from `Wasm.syscall`, so `Net.Transport.probeReport` cleanly selects the POSIX
  socket path (`AF_XDP no`, `io_uring no`, `kqueue no`, backed by `env.sock_*` +
  `env.sock_poll`), while `Sys.pipeOpt`, `Sys.fork`, `Sys.waitpid`, and
  `Sys.mmapShared` execute across real Node `worker_threads` + `env.shm` so
  `Sui.ExecParallel`, `Sui.Snapshot`, `tests/ipc`, `tests/sys`, and
  `client/Walkers` run genuinely in parallel on wasm32.
- `leansui cpu` (`Cpu.report`) on wasm32 says so, instead of listing x86-64
  features it does not have.

## The browser's hardware: SIMD128 and workers

What a browser gives a wasm module beyond WebAssembly 1.0, what each part of this client does with
it, and what was measured and left out (Apple M5 Pro, Node v24.17.0 / V8 13.6, Node v26.13.1, and
headless Chrome 158; numbers under "Measured results" below).

### SIMD128 (`--simd`, `build/leanverify-simd.wasm`)

A kernel takes a SIMD128 form only where that measured faster than its scalar form in V8:

| kernel | SIMD128 form | result |
|---|---|---|
| `memeq` / `zeroRun` / `plainRun` | 32 bytes a step (two `v128.load`) | **2.2 to 2.9x** (43 to 98 GB/s against 19 to 33 GB/s on 1 MiB): **used** |
| ChaCha20 (`ChaChaPoly.xorStream`) | 4-lane `i32x4` (256 B/iter, `i8x16.shuffle` for rot16/rot8, 4×4 transpose + XOR) | **2.33x** (2,236 against 958 MB/s on 1 MiB): **used** (`--kernel chacha20=simd4\|scalar`) |
| SHA-256 (`Sha256.blocks`) | 4-word `i32x4` message schedule (`i8x16.shuffle` byte swap) ahead of scalar rounds | **1.15x** (563 against 489 MB/s on 1 MiB): **used** (`--kernel sha256=simd\|scalar`) |
| BLS12-381 `Fp2` & `Fp6`/`Fp12` limb tower | two-lane `i64x2` `extmul_low_i32x4_u` products + 30-bit limb-resident tower | **1.44x** pairing (`625 µs` against `900 µs` scalar): **used** (`--kernel fp2=fused`, `tower=lt`) |
| BLAKE2b compression | two lanes (rows as pairs of `i64x2`, G on four columns at once, `i8x16.shuffle` for rotations) | **0.46x** of the scalar kernel (532 against 1,157 MB/s): optional (`--kernel blake2b=simd`), scalar default |

Relaxed SIMD is not used: none of its instructions (relaxed swizzle, FMA, laneselect, dot products)
fits a kernel here without changing the integer arithmetic, and engines that have SIMD128 differ in
whether they have it.

A `Fp` squaring kernel (91 products instead of 169, from doubled cross products) was also written and
measured: no faster in V8 than the multiplication (Op 2 16.7 ms without it, 16.9 ms with it), since the
reduction and the carries dominate; it is not in the compiler.

### Which module a host loads

`tools/wasm/detect.mjs`:

- **SIMD128**: `WebAssembly.validate` of a 31-byte module whose one function returns a `v128.const`.
  True: load `leanverify-simd.wasm`; false: `leanverify.wasm`. (Every current Chrome, Firefox, Safari
  16.4+ and Node 16+ says true.)
- **Shared memory**: `SharedArrayBuffer` and `Atomics` exist and the page is cross-origin isolated
  (`crossOriginIsolated === true`, which needs `Cross-Origin-Opener-Policy: same-origin` and
  `Cross-Origin-Embedder-Policy: require-corp`); in Node, always. True: the pool feeds its workers
  through the shared ring; false: by posted copies. Both give the same results.
- **Workers**: `navigator.hardwareConcurrency` (4 when the engine does not say).

### Worker pool (`tools/wasm/leanverify-pool.mjs`)

One `leanverify` instance per Web Worker (or Node worker thread), each with its own linear memory.
The module is compiled once and the `WebAssembly.Module` posted to every worker.

```js
import { createPool } from './tools/wasm/leanverify-pool.mjs';
import { detect } from './tools/wasm/detect.mjs';
const d = detect();                                   // { simd, sharedMemory, cores, module }
const pool = await createPool({ url: `/build/${d.module}`, size: d.cores });  // or { bytes } / { module }
const walk = await pool.bundleWalk(bundleBytes);      // Op 6 over every worker, see below
const r = await pool.run(2, checkpointRequest);       // any op: { status, out, ms }
const rs = await pool.runMany(3, objectRequests);     // as many at once as there are workers
pool.close();
```

- `bundleWalk(bundle, { anchor, first, stop, parts })` sends Op 6 to `parts` workers (default: all),
  part `k` checking the certificates of the epochs `i ≡ k (mod parts)`, each under the committee of
  the entry before it. The walk passes only if every part passes; it returns `{ status, checked,
  pairings, committees, final: { epoch, sequence, digest, committee }, ms, partMs }`, the same final
  epoch, checkpoint, digest and committee bytes as Op 1 over the whole bundle (checked by
  `tests/wasm/test_pool.mjs`). A refusal names the part and its reason.
- The ring (`tools/wasm/leanverify-ring.mjs`): a `SharedArrayBuffer` with a control word the idle
  workers `Atomics.wait` on, 64 job slots (op, id, offsets and lengths of a header and its data) and an
  arena of 32 MiB by default. A bundle is written there once, however many workers read it; each
  worker claims a slot with `Atomics.compareExchange` and copies header and data from the shared
  buffer straight into its own linear memory, which is the one copy left. A request that does not fit
  the arena runs on a worker of its own.
- Without shared memory each request is posted to an idle worker (one structured-clone copy per
  request).
- A trap in an instance (a panic) fails that job only: the pool starts a fresh instance in its place.

#### Why not wasm threads over one shared memory

A threaded build (one `WebAssembly.Memory({ shared: true })`, every worker an instance over it) would
make even the copy into each worker go away, but leanc's runtime is single-threaded by design: the
size-class free lists and the bump pointer in the runtime page, the reference counts (plain `i64`
adds), the globals initialized on first entry, and the active data segments (rewritten by every
instantiation) would all have to become per-thread or atomic, and the kernels' scratch in the runtime
page per thread. The pool gets the parallelism without any of that: for the bundle walk 8 workers
take 434 ms (Node) and 543 ms (Chrome) against 3.3 and 3.6 s for one, and feeding them through the
ring or by copies measured the same within the noise of the busy machine (the 2.1 MB copy into each
worker is a small part of a walk). So the compiler has no `--threads`; the 32-bit
acquire/release pair stays a plain load and store (see below).

## Host import contract (`env.*`)

`rt/Wasm.lean` binds Linux syscall numbers to on-demand `env.*` host imports.
Crucially, `leanc/elab.c` tracks syscall reachability **per constant syscall
number** (and splits `open` by `flags == 0` vs writable flags, and `mmap` by
private vs shared vs file-backed flags), and `gen_wasm.c` suppresses `env.fs_write`
when no fd-producing import is reachable and `env.proc_getpid` when no `Sys.fork`
is reachable. As a result, a compiled `.wasm` module imports **only** the `env.*`
functions its reachable code actually calls:

| Import group | Imports & signatures | When imported |
|---|---|---|
| Core (browser-minimal) | `env.exit(code: i32)`, `env.write_stdout(ptr, len) -> i32`, `env.write_stderr(ptr, len) -> i32` | Always / reachable stdout, stderr, exit |
| Clock / Entropy / Sleep | `env.clock_ms() -> i64`, `env.random_bytes(ptr, len) -> i32`, `env.proc_sleep_ms(ms: i32) -> i32` | Reachable `clock_gettime`, `getrandom`, `nanosleep` |
| Buffer I/O | `env.input_len() -> i32`, `env.input_read(ptr, off, len) -> i32`, `env.output_write(ptr, len) -> i32` | Reachable `Wasm.readInput` / `Wasm.writeOutput` |
| Read-only FS | `env.fs_open(pathPtr, pathLen) -> i32`, `env.fs_read(fd, ptr, len) -> i32`, `env.fs_close(fd) -> i32` | Reachable `IO.FS.readBinFile` / read-only `open` |
| Writable FS | `env.fs_open_flags(p, l, flags, mode) -> i32`, `env.fs_write(fd, p, l) -> i32`, `env.fs_pread(fd, p, l, off: i64) -> i32`, `env.fs_pwrite(fd, p, l, off: i64) -> i32`, `env.fs_fsync(fd) -> i32`, `env.fs_ftruncate(fd, len: i64) -> i32`, `env.fs_stat(p, l, out) -> i32`, `env.fs_fstat(fd, out) -> i32`, `env.fs_statfs(p, l, out) -> i32`, `env.fs_unlink(p, l) -> i32`, `env.fs_rename(o, ol, n, nl) -> i32`, `env.fs_mkdir(p, l, mode) -> i32`, `env.fs_lseek(fd, off: i64, w) -> i64`, `env.fs_mmap_file(fd, off: i64, dst, len) -> i32` | Reachable writable filesystem (`Sys`, `Sui.Store`, `Sui.Snapshot`) |
| TCP/UDP Sockets & DNS | `env.sock_open(dom, typ, proto) -> i32`, `env.sock_connect(fd, ip, port) -> i32`, `env.sock_bind(fd, ip, port) -> i32`, `env.sock_listen(fd, bl) -> i32`, `env.sock_accept(fd, out) -> i32`, `env.sock_getsockname(fd, out) -> i32`, `env.sock_setsockopt(fd, lvl, opt, v) -> i32`, `env.sock_send(fd, p, l) -> i32`, `env.sock_recv(fd, p, l) -> i32`, `env.sock_sendto(fd, p, l, ip, port) -> i32`, `env.sock_recvfrom(fd, p, l, out) -> i32`, `env.sock_close(fd) -> i32`, `env.sock_poll(fds, n, ms) -> i32`, `env.dns_resolve(h, l, out) -> i32` | Reachable sockets / DNS (`Net.Transport`, `Net.Https`, `leansui`) |
| Pipes, Workers & CLI | `env.pipe_open(outFds) -> i32`, `env.fd_fcntl(fd, cmd, arg) -> i32`, `env.worker_fork(siteId, framePtr, nLocals) -> i32`, `env.worker_wait(pid, outSt, opt) -> i32`, `env.worker_kill(pid, sig) -> i32`, `env.proc_getpid() -> i32`, `env.proc_argc() -> i32`, `env.proc_argv(idx, p, cap) -> i32` | Reachable `Sys.pipe`, `Sys.fork`, `Sys.waitpid`, `Rt.argv` (`tests/ipc`, `Sui.ExecParallel`, `Sui.Snapshot`, `client/Walkers`) |
| Multi-memory IPC | `env.memory` (private Memory 0) + `env.shm` (shared Memory 1, `WebAssembly.Memory({ shared: true })`) | ONLY when `Sys.mmapShared` or `Sys.fork` is reachable (`has_shm`) |

`mprotect(..., PROT_EXEC)` returns `-EACCES`, so `Fast.codeLoad` always takes
portable Lean paths.

In particular, `build/leanverify.wasm` and `build/leanverify-simd.wasm` STILL
define a single private memory and import **strictly 3 host functions** (verified
by `tests/wasm/test_leanverify.mjs`):
- `env.exit(code: i32) -> ()`
- `env.write_stdout(ptr: i32, len: i32) -> i32`
- `env.write_stderr(ptr: i32, len: i32) -> i32`

They work unmodified in browsers, Web Workers, Service Workers, Deno, Bun, and
Node.

### Multi-memory shared IPC (`env.shm`) & worker-thread `Sys.fork`

When a module reaches `Sys.mmapShared` or `Sys.fork`, `leanc` enables multi-memory
mode (`has_shm = true`) automatically without adding any overhead or imports to
non-shared modules:

- **Private heap + shared IPC region**: Memory 0 (`env.memory`) remains private
  per worker thread, so `Rt.lean`'s bump allocator, free lists, refcounting, BSS
  globals, and kernel scratch require zero locks. `Sys.mmapShared` grows Memory 1
  (`env.shm`, a `SharedArrayBuffer`-backed `WebAssembly.Memory`) and tags returned
  pointers with bit 31 (`0x80000000`).
- **Real Wasm `0xFE` atomics & futex**: When `has_shm` is set, `Mem.*` load/store,
  `loadAcquire`/`storeRelease` (32/64-bit), `cas32`/`cas64`, `xadd64`, `xchg32`,
  and cross-memory `memory.copy` dispatch on bit 31 and emit real WebAssembly
  `0xFE` atomic instructions on Memory 1. `Sys.futexWait` / `Sys.futexWake` lower
  directly to `memory.atomic.wait32` and `memory.atomic.notify` on Memory 1.
- **Compiler-assisted `Sys.fork` continuations**: At each `Sys.fork` call site,
  `gen_wasm.c` spills the active function's locals to a BSS frame, invokes
  `env.worker_fork(siteId, framePtr, nLocals)`, and emits a per-site resume entry
  dispatched by `__leanc_fork_resume(siteId)`. Under Node (`tests/wasm/host_env.mjs`,
  `io_broker.mjs`, `worker_fork.mjs`), the host snapshots the parent's Memory 0
  into a new `worker_threads.Worker`, shares `env.shm` and open pipes/FDs, and
  invokes `__leanc_fork_resume(siteId)` so child workers execute the `pid == 0`
  branch across real OS threads (`tests/ipc.lean`, `tests/sys.lean`,
  `lib/Sui/ExecParallel.lean`, `lib/Sui/Snapshot.lean`, `client/Walkers.lean`).
- **Synchronous Node I/O broker (`tests/wasm/io_broker.mjs`)**: Local disk files
  (`fd >= 100000`) run synchronously via Node `fs.*Sync`; TCP/UDP sockets, DNS,
  POSIX refcounted pipes, and child worker lifecycles bridge synchronously via a
  single lazy `worker_threads.Worker` using `SharedArrayBuffer` `Atomics.wait` /
  `Atomics.notify` + `receiveMessageOnPort`.

## `build/leanverify.wasm` binary ABI (for W3 / W4)

`client/VerifyWasm.lean` packages Sui committee-bundle verification, BLS12-381
checkpoint verification, certified output-object extraction, and cryptographic
hashes behind a pure buffer-passing ABI.

### Exports

| Export | Wasm signature | Description |
|---|---|---|
| `memory` | `WebAssembly.Memory` | Linear memory |
| `_start` | `() -> ()` | Optional initializer (also triggered lazily) |
| `alloc` | `(size: i32) -> i32` | Allocate a request buffer in linear memory (`Rt.alloc`, min 16 B) |
| `free` | `(ptr: i32, size: i32) -> ()` | Free a buffer previously returned by `alloc` |
| `out_ptr` | `() -> i32` | Pointer to the most recent result/error buffer in linear memory |
| `out_len` | `() -> i32` | Byte length of the most recent result/error buffer |
| `clear_output` | `() -> ()` | Free the current output buffer and reset `out_ptr`/`out_len` to 0 |
| `verify_committee_bundle` | `(inPtr: i32, inLen: i32) -> i32` | Op 1: verify a `.epochs` bundle from genesis or a trusted checkpoint |
| `verify_checkpoint` | `(inPtr: i32, inLen: i32) -> i32` | Op 2: verify a checkpoint's BLS12-381 certificate, txs, effects (and optionally output objects) |
| `verify_output_object` | `(inPtr: i32, inLen: i32) -> i32` | Op 3: verify a checkpoint + all output objects and extract one certified BCS object |
| `blake2b_256` | `(inPtr: i32, inLen: i32) -> i32` | Op 4: BLAKE2b-256 hash of input bytes |
| `sha256` | `(inPtr: i32, inLen: i32) -> i32` | Op 5: SHA-256 hash of input bytes |
| `verify_committee_bundle_part` | `(inPtr: i32, inLen: i32) -> i32` | Op 6: verify one shard (`part` of `parts`) of a `.epochs` bundle for Web Worker parallelism |
| `verify_object_light` | `(inPtr: i32, inLen: i32) -> i32` | Op 7: light-mode object verification from gRPC parts (`SUIOV001`, see `docs/OBJECT-VERIFY.md`) |
| `advance_committee` | `(inPtr: i32, inLen: i32) -> i32` | Op 8: advance a `SUITC001` committee one epoch from an end-of-epoch checkpoint (`SUICA001`) |
| `facts` | `(op: i32, inPtr: i32, inLen: i32) -> i32` | Ops 20–31: the facts WalrusOS acts on, from verified objects, effects and bodies (`docs/FACTS.md`) |
| `run_op` | `(op: i32, inPtr: i32, inLen: i32) -> i32` | Unified dispatcher (`op` in `1..8`, and `20..31` as `facts`) |

### Status codes

Every op returns a `u32` status code and populates the output buffer
(`out_ptr()`, `out_len()`). Calling any op automatically frees the previous
output buffer.

| Code | Constant | Output buffer contents |
|---:|---|---|
| `0` | `statusOk` | Binary result payload (format per op below) |
| `1` | `statusBadInput` | UTF-8 error string (malformed request / framing) |
| `2` | `statusRefused` | UTF-8 refusal reason (cryptographic / protocol verification failure) |
| `3` | `statusNotFound` | UTF-8 message (Op 3: requested object not present in certified outputs) |

### Common wire structures (all integers little-endian)

#### `CommitteeBytes` (`12 + 104 * count` bytes)

```text
[0..8)                  u64   epoch
[8..12)                 u32   validator_count (N)
for i in 0..N:
  [12 + 104*i .. +96)   [96]  BLS12-381 G2 public key (compressed)
  [+96 .. +104)         u64   stake (voting weight)
```

#### `Prev` (49 bytes, optional chain continuity link)

```text
[0..8)    u64   sequence_number
[8..16)   u64   epoch
[16]      u8    end_of_epoch (0 or 1)
[17..49)  [32]  previous checkpoint summary digest
```

### Op 1 — `verify_committee_bundle`

Verifies a Sui epoch-change bundle (`mainnet.epochs` format) sequentially with
full BLS12-381 pairing verification at every epoch boundary.

- **Request (mode 0 — from genesis)**:
  ```text
  [0]       u8    mode = 0
  [1..33)   [32]  genesis_anchor_digest (all-zero = built-in mainnet genesis digest)
  [33..37)  u32   max_steps (0 = walk all entries in bundle)
  [37..)    [..]  raw .epochs bundle bytes
  ```
- **Request (mode 1 — from a trusted checkpoint)**:
  ```text
  [0]       u8    mode = 1
  [1..9)    u64   trusted_sequence_number
  [9..41)   [32]  trusted_summary_digest
  [41..45)  u32   max_steps (0 = walk all remaining entries)
  [45..)    [..]  raw .epochs bundle bytes
  ```
- **Response (`status == 0`)**:
  ```text
  [0..8)    u64   final_epoch
  [8..16)   u64   last_sequence_number
  [16..48)  [32]  last_summary_digest
  [48..52)  u32   verified_count (mode 0: steps + 1 incl. genesis; mode 1: steps)
  [52..)    [..]  CommitteeBytes for final_epoch
  ```

### Op 6 — `verify_committee_bundle_part`

Parallel shard verifier designed for a pool of Web Workers: splits `[first,
stop)` across `parts` workers (`part ∈ [0, parts)`). Every shard independently
checks the genesis anchor and verifies its disjoint subset of epoch-transition
BLS12-381 certificates.

- **Request**:
  ```text
  [0..32)   [32]  genesis_anchor_digest (all-zero = mainnet genesis digest)
  [32..36)  u32   first_entry (0-based)
  [36..40)  u32   stop_entry (0 = bundle.entries.size)
  [40..44)  u32   part (worker index, 0 <= part < parts)
  [44..48)  u32   parts (total worker count, >= 1)
  [48..)    [..]  raw .epochs bundle bytes
  ```
- **Response (`status == 0`)**:
  ```text
  [0..4)    u32   checked_entries
  [4..8)    u32   bls_pairings_verified
  [8..12)   u32   committees_decoded
  if stop_entry > 0:
    [12..20)  u64   final_epoch
    [20..28)  u64   last_sequence_number
    [28..60)  [32]  last_summary_digest
    [60..)    [..]  CommitteeBytes for final_epoch
  ```

### Op 2 — `verify_checkpoint`

Verifies a full Sui checkpoint blob (BCS `CheckpointData`) against a certified
`CommitteeBytes`: validates the BLS12-381 aggregate signature over the
committee's stake quorum (>2/3), content digest, transaction digests, effects
digests, optional `Prev` chain link, and (when `flags & 2 != 0`) authenticates
every output object digest against its certified transaction effects.

- **Request**:
  ```text
  [0]       u8    flags (bit 0 = has_prev, bit 1 = check_output_objects)
  [1..5)    u32   committee_len
  [5 .. +committee_len)          CommitteeBytes
  if has_prev: [+0 .. +49)       Prev
  [pos .. end)                   raw checkpoint blob (.chk BCS bytes)
  ```
- **Response (`status == 0`, 96 bytes)**:
  ```text
  [0..8)    u64   epoch
  [8..16)   u64   sequence_number
  [16..48)  [32]  summary_digest
  [48..80)  [32]  content_digest
  [80..88)  u64   timestamp_ms
  [88..92)  u32   tx_count
  [92..96)  u32   output_object_count
  ```

### Op 3 — `verify_output_object`

Performs full checkpoint verification (BLS12-381 certificate + txs + effects +
all output object digests) and returns the authenticated BCS bytes of a
requested output object.

- **Request**:
  ```text
  [0]       u8    flags (bit 0 = has_prev)
  [1..33)   [32]  object_id
  [33..41)  u64   expected_version (0xFFFFFFFFFFFFFFFF = match any version)
  [41..45)  u32   committee_len
  [45 .. +committee_len)         CommitteeBytes
  if has_prev: [+0 .. +49)       Prev
  [pos .. end)                   raw checkpoint blob (.chk BCS bytes)
  ```
- **Response (`status == 0`)**:
  ```text
  [0..8)      u64   epoch
  [8..16)     u64   sequence_number
  [16..48)    [32]  checkpoint_summary_digest
  [48..80)    [32]  object_id
  [80..88)    u64   object_version
  [88..120)   [32]  object_digest (certified in transaction effects)
  [120..124)  u32   bcs_len
  [124..)     [..]  certified BCS-encoded Sui Object bytes
  ```

### Op 7 — `verify_object_light` (light mode, for browsers)

Wraps `Sui.verifyObjectBundleBytes`. Input is a `SUIOV001` bundle exactly as documented in
`docs/OBJECT-VERIFY.md` §2 (committee as `SUITC001`, checkpoint as raw `GetCheckpointResponse`
protobuf when `flags & 4`, effects BCS, object BCS, optional expected id/version). This needs
only the object's own checkpoint summary + signature + contents (~5–10 KB), not the full
checkpoint blob that Op 3 needs.

- **Response (`status == 0`)**: the `verifyObjectBundleBytes` success payload without its leading
  `0x00`: `id (32) | version (u64) | digest (32) | checkpointSeq (u64) | epoch (u64) |
  previousTx (32) | storageRebate (u64) | flags (u8) | len+ownerBcs | len+typeTagUTF8 |
  len+bcsContents`.
- **Response (`status == 2`)**: typed frame `code (u8, 1..16) ++ u32le(msgLen) ++ msgUTF8`
  (codes as in `ObjectVerifyError.code`).

### Op 8 — `advance_committee`

Wraps `Sui.advanceCommitteeBytes`. Input is `SUICA001` (`flags & 1` = checkpoint is a
`GetCheckpointResponse` protobuf). The checkpoint must be the end-of-epoch checkpoint of the
committee's epoch; it is BLS-verified against the committee, and its `next_epoch_committee` is
checked (`Committee::new` invariants, G2 keys on curve).

- **Response (`status == 0`)**: `SUITC001` state for epoch + 1.
- **Response (`status == 2`)**: typed frame `code (u8) ++ u32le(msgLen) ++ msgUTF8`.

A `SUITC001` state can be assembled from an Op 6 response (`stop_entry = E`) as
`"SUITC001" ++ resp[12..60) ++ CommitteeBytes[8..)` (epoch, certified-at sequence and digest,
member count, members); `TrustedCommittee.decode` re-checks stake totals and G2 points.

### Op 4 & Op 5 — `blake2b_256` & `sha256`

- **Request**: raw message bytes.
- **Response (`status == 0`)**: 32-byte digest.

### Minimal browser / Node JS usage

```js
const td = new TextDecoder();
let memory;
const { instance } = await WebAssembly.instantiate(wasmBytes, {
  env: {
    write_stdout: (_ptr, len) => len >>> 0,
    write_stderr: (ptr, len) => {
      console.error(td.decode(new Uint8Array(memory.buffer, ptr >>> 0, len >>> 0)));
      return len >>> 0;
    },
    exit: (code) => { throw new Error(`leanverify exit(${code >>> 0})`); },
  },
});
const ex = instance.exports;
memory = ex.memory;

function callOp(fn, inputBytes) {
  const ptr = ex.alloc(inputBytes.length) >>> 0;
  if (inputBytes.length > 0) {
    new Uint8Array(memory.buffer, ptr, inputBytes.length).set(inputBytes);
  }
  const status = fn(ptr, inputBytes.length >>> 0) >>> 0;
  ex.free(ptr, inputBytes.length >>> 0);
  const outPtr = ex.out_ptr() >>> 0;
  const outLen = ex.out_len() >>> 0;
  // Copy out of linear memory before the next call (memory.grow detaches views).
  const out = new Uint8Array(memory.buffer.slice(outPtr, outPtr + outLen));
  return { status, out };
}
```

> **Note on memory reuse**: always copy `out` before calling another op (each
> call frees the previous output buffer and may call `memory.grow`, detaching
> existing `ArrayBuffer` views). Calling `ex.free(ptr, len)` after each op
> returns request buffers to `Rt`'s free list; repeated calls stabilize linear
> memory usage with zero leaks.

## Building and testing

```sh
# Build the browser/worker verification module, its SIMD128 build, and full wasm32 CLI
make build/leanverify.wasm build/leanverify-simd.wasm build/leansui-simd.wasm

# Run the full wasm32 test suite twice (all 59 tests each, 0 skipped, plain and --simd),
# multi-worker parallel replay verification, leanverify.wasm + leanverify-simd.wasm ABI
# (asserting strictly 3 imports), the worker pool, facts checks, and Main.lean --all
make test-wasm

# Time the modules op by op, and the worker pool (Node); bench.html does the same in a browser
node tools/wasm/bench.mjs build/leanverify.wasm build/leanverify-simd.wasm

# Run with bit-for-bit stdout comparison against native arm64-macos binaries
COMPARE_ARM64=1 make test-wasm

# Run a live mainnet checkpoint verification (HTTPS/TLS 1.3 + 4 worker threads) from wasm32
node tests/wasm/run.mjs build/leansui-simd.wasm checkpoint --walkers 4

# Compile any Lean program to wasm32 and run it under Node
build/leanc-host --target wasm32 --simd -I rt -I lib -o /tmp/bls.wasm tests/bls12381.lean
node tests/wasm/run.mjs /tmp/bls.wasm
```

On macOS with Xcode installed alongside newer Command Line Tools, prefix `make`
with `DEVELOPER_DIR=/Applications/Xcode.app/Contents/Developer` if `/usr/bin/cc`
fails to link `build/leanc-host`.

## Measured results

### Full host I/O, worker-thread parallelism & SIMD128 ChaCha20 pass (2026-11-30, Apple Silicon, Node v26.13.1)

- **`make test-wasm COMPARE_ARM64=1`**: **59 passed, 0 failed, 0 skipped** in both plain wasm32 and
  `--simd` builds (`ipc`, `sys`, `sui_snapshot`, `sui_store`, `net_transport`, `sui_exec_parallel`,
  and `kernels` all run unchanged on wasm32; all 54 non-panic tests match native `arm64-macos` stdout
  bit-for-bit, and all 5 panic tests trigger the exact expected panics).
- **Multi-worker parallel replay (`tests/wasm/test_parallel_replay.mjs`)**: `sui_exec_parallel.wasm`
  forks and reaps **22 real Node `worker_threads`** across mainnet checkpoints `342451158`,
  `342451159`, and `342451161` with bit-for-bit effects & output-object parity.
- **Zero-I/O browser verifier preserved (`tests/wasm/test_leanverify.mjs`, `test_pool.mjs`,
  `test_facts.mjs`)**: both `build/leanverify.wasm` (1,106,831 B) and `build/leanverify-simd.wasm`
  (1,345,802 B) import **strictly 3 host functions** (`env.exit`, `env.write_stderr`,
  `env.write_stdout`) with a single private memory, pass all ABI + light-object + 11/11 facts checks,
  and complete the 4-worker genesis-to-epoch-1324 bundle walk in **496 ms** (`--simd`).
- **Live mainnet HTTPS/TLS 1.3 & multi-worker CLI (`build/leansui-simd.wasm` under Node)**:
  - `checkpoint 342451161 --walkers 4`: **VALID** (live HTTPS fetch 130 ms over pure-Lean TLS 1.3 +
    SIMD128 ChaCha20-Poly1305, 1,306 certs walked across 4 worker threads in 775 ms, verify 5 ms).
  - `checkpoint --walkers 4`: live mainnet tip `350675567` (epoch 1327, 20 binary-search probes +
    3 epoch transitions + 61-key JWK auth + 1,325 certs across 4 walkers) — **VALID** (verify 6 ms).
  - `replay tests/fixtures/chk/342451158.chk --workers 4`: **3/3 executed matched byte-for-byte,
    0 mismatched** (103 ms, 12 waves, maxWidth 4, 4 workers).
- **SIMD128 4-lane ChaCha20 (`tools/bench/Kernels.lean`, check `[4af4dc654313]` identical across all targets)**:
  - `chacha20-1m`: wasm32 scalar **958 MB/s** → wasm32 `--simd` **2,236 MB/s** (**2.33× speedup**;
    arm64-macos portable 791 MB/s). `tests/kernels.lean` verifies 2,000 randomized inputs across lengths
    0..600 bytes plus 32-bit block-counter wraparound with 0 differences.
  - Other `--simd` kernels on Node v26: `sha256-1m` **563 MB/s**, `blake2b-1m` **1,525 MB/s**,
    `crc32c-1m` **2,314 MB/s**, `zerorun-1m` **97,612 MB/s**, `plainrun-1m` **89,478 MB/s**,
    `sameat-1m` **67,108 MB/s**, `pairing` **625 µs** (vs 900 µs scalar, 603 µs arm64-macos).

All measurements below were recorded on Apple Silicon (macOS arm64, Node
v24.17.0 / V8) on branch `wasm`:

### Browser hardware pass (2026-11-29, Apple M5 Pro, 18 cores, Node v24.17.0 / V8 13.6, HeadlessChrome 158)

"Before" is `build/leanverify.wasm` built from the same sources by the compiler of commit 5808e24;
"after" is this one, without and with `--simd`. Measured on an Apple M5 Pro host under shared load
(load average 10 to 22), so single numbers move by 10 to 20% from run to run; every table interleaves
the modules and keeps the best of several runs, and the ratios held across runs.

Module sizes:

| module | bytes | gzip -9 |
|---|---:|---:|
| before | 633,031 | 154,357 |
| `build/leanverify.wasm` | 675,055 | 163,507 |
| `build/leanverify-simd.wasm` | 675,134 | 163,547 |

One instance, Node (`node tools/wasm/bench.mjs build/leanverify-before.wasm build/leanverify.wasm
build/leanverify-simd.wasm`, best of 2 for the walk, of 9 for checkpoints and objects, of 5 for hashes):

| op | before | after | after, `--simd` |
|---|---:|---:|---:|
| bundle walk, genesis to epoch 1324 (Op 1) | 5,206 ms | 3,278 ms (1.59x) | 3,269 ms (1.59x) |
| checkpoint 342451161, its 125-member certificate (Op 2) | 18.9 ms | 14.1 ms (1.34x) | 13.0 ms (1.45x) |
| checkpoint 342451161 and every output object (Op 2, flag 2) | 21.3 ms | 14.4 ms (1.48x) | 14.1 ms (1.51x) |
| object 0x6 from checkpoint 342451161 (Op 3) | 21.4 ms | 13.2 ms (1.62x) | 12.8 ms (1.67x) |
| sha256 of 16 MiB (Op 5, with the copy in) | 148 MB/s | 423 MB/s (2.86x) | 417 MB/s (2.82x) |
| blake2b-256 of 16 MiB (Op 4, with the copy in) | 603 MB/s | 1,127 MB/s (1.87x) | 1,093 MB/s (1.81x) |

One instance in a worker, headless Chrome (`tools/wasm/bench.html`, served with COOP/COEP; `ms` as
the worker timed `run_op`):

| op | before | after | after, `--simd` |
|---|---:|---:|---:|
| bundle walk, genesis to epoch 1324 (Op 1) | 5,910 ms | 3,877 ms | 3,565 ms |
| checkpoint 342451161 and every output object (Op 2, flag 2) | 24.6 ms | 17.7 ms | 17.7 ms |
| object 0x6 from checkpoint 342451161 (Op 3) | 24.6 ms | 17.7 ms | 17.7 ms |
| sha256 of 16 MiB (Op 5) | 130 MB/s | 379 MB/s | 382 MB/s |
| blake2b-256 of 16 MiB (Op 4) | 635 MB/s | 1085 MB/s | 1087 MB/s |

Kernels (`tools/bench/Kernels.lean`, Node; check values identical on all four builds and arm64):

| | before | after | after, `--simd` | arm64-macos (leanc) |
|---|---:|---:|---:|---:|
| `sha256-1m` | 145 MB/s | 394 MB/s (2.7x) | 401 MB/s | 3,032 MB/s (SHA instructions) |
| `sha256-many` (4096 x 300 B) | 132 MB/s | 354 MB/s (2.7x) | 351 MB/s | 1,212 MB/s |
| `blake2b-1m` | 610 MB/s | 1,118 MB/s (1.8x) | 1,118 MB/s | 1,211 MB/s |
| `blake2b-many` (4096 x 300 B) | 451 MB/s | 836 MB/s (1.9x) | 836 MB/s | 847 MB/s |
| `zerorun-1m` | 23,860 MB/s | 23,342 MB/s | 67,108 MB/s (2.9x) | 32,148 MB/s |
| `plainrun-1m` | 18,512 MB/s | 19,173 MB/s | 53,687 MB/s (2.9x) | 27,344 MB/s |
| `sameat-1m` (memeq) | 19,522 MB/s | 20,648 MB/s | 42,949 MB/s (2.2x) | 27,840 MB/s |
| `fp-mul` (chain) | 88 ns | 58 ns (1.5x) | 59 ns | 22 ns |
| `bls-cert` (checkpoint 342451161's certificate, best of 2 x 300) | 3,170 us | 1,963 us (1.6x) | — | 1,144 us |

The 2x target was met by SHA-256 (2.7 to 2.9x) and the SIMD128 scans (2.2 to 2.9x), nearly by BLAKE2b
(1.8 to 1.9x), and not by BLS12-381 on one thread (1.5 to 1.6x: `sub_mont381`, `sub_add381` and
`sub_sub381` are 87% of a bundle walk now, and the multiply is near the 30-bit-limb form's bound in
V8); across 8 workers the walk is 11 to 12x faster than one instance was before (below).

Worker pool, Node (`tools/wasm/bench.mjs`, `build/leanverify-simd.wasm`, best of 2, wall time from
the first post to the last result):

| workers | walk, ring | walk, copies | 16 checkpoints with their objects, ring | the same, copies |
|---:|---:|---:|---:|---:|
| 1 | 3,317 ms | 3,102 ms | 234 ms | 235 ms |
| 2 | 1,574 ms | 1,623 ms | 115 ms | 112 ms |
| 4 | 794 ms | 834 ms | 59 ms | 63 ms |
| 8 | 434 ms | 448 ms | 32 ms | 33 ms |

Worker pool, headless Chrome (`crossOriginIsolated` true):

| workers | walk, ring | walk, copies | 16 checkpoints with their objects, ring | the same, copies |
|---:|---:|---:|---:|---:|
| 1 | 3,831 ms | 3,854 ms | 281 ms | 283 ms |
| 2 | 1,940 ms | 1,967 ms | 141 ms | 141 ms |
| 4 | 1,002 ms | 1,001 ms | 70 ms | 70 ms |
| 8 | 543 ms | 566 ms | 38 ms | 35 ms |

Tests: `make test-wasm` with `COMPARE_ARM64=1` passes for both builds (54 passed, 0 failed, 5 skipped
each, stdout identical to arm64-macos), `tests/wasm/test_leanverify.mjs` passes for both modules,
`tests/wasm/test_pool.mjs` passes for both (the 4-worker walk ends at epoch 1324 with Op 1's digest
and committee bytes, ring and copies; a tampered bundle, a wrong anchor and a tampered checkpoint are
refused), and `client/Main.lean --all` validates in both. `tests/kernels.lean` (each kernel against its
Lean definition: SHA-256 10,000 cases, BLAKE2b 10,000 of every length to 4 KiB, `Fp` multiply, square,
add, sub 20,000 each and 40,000 on any 384-bit inputs, the `Fp2` operations 10,000, the scans 10,000
each) prints the same lines on arm64, wasm32 and wasm32 `--simd`; a deliberately broken SHA-256,
BLAKE2b, `Fp2.mul` or SIMD zero-run kernel (and a broken squaring form, since dropped) makes it report
thousands of differences.

Native output: every executable of `tests/*.lean`, `client/Main.lean`, `tools/bench/Bench.lean` and
`client/VerifyWasm.lean` for `x86_64-linux`, `x86_64-macos`, `arm64-macos` and `arm64-linux` (244)
is byte-identical (SHA-256) before and after this pass.

### Module sizes

| Artifact | Functions | Constants | Uncompressed | gzip | Host imports |
|---|---:|---:|---:|---:|---|
| `build/leanverify.wasm` | 483 | 107 | 525,255 B (513 KiB) | 131,970 B (129 KiB) | `env.exit`, `env.write_stdout`, `env.write_stderr` |
| `client/Main.lean --all` | 2,647 | 467 | 4,461,545 B (4.25 MiB) | — | passes `WebAssembly.validate` |

### After merging the hardware paths (2026-11-29, Apple M5 Pro, Node v24.17.0)

- `make test-wasm COMPARE_ARM64=1`: **53 passed, 0 failed, 5 skipped** (`ipc`, `sys`,
  `sui_snapshot`, `sui_store`, and now `net_transport`, which opens real UDP/TCP sockets). The
  hardware work's new tests `hw_crypto`, `net_bpf`, `net_packet` and `sui_exec_parallel` run on
  wasm32 with stdout identical to arm64; `tests/wasm/test_leanverify.mjs` passes every assertion
  (Computer, Vault and Blob light proofs and their refusals, 1324 -> 1326 committee advance).
- `build/leanverify.wasm`: 633,031 bytes, 525 functions, 112 constants, the same size and
  function count as before the merge (a few call indices moved).
- `client/Main.lean --all` (now with `Net.Transport`, `Net.IoUring`, `Net.Xdp`, `Net.Bpf`,
  `Sui.ExecParallel`, `P2pTile`): 5,053,258 bytes, passes `WebAssembly.validate`.
- `tools/bench/Bench.lean` as wasm32: `crc32c-1m` 390 MB/s and `aesgcm-1m` 95 MB/s (portable paths;
  arm64 runs the same portable code at 268 and 70 MB/s, and its hardware paths at 12,240 and
  2,050 MB/s), `bls-cert` 2.70 ms, `move-replay-9769` 89 ms (99 and 102 ms in two later runs under load; arm64: 79 ms), `move-loop` 77 M
  Move instructions/s (arm64: 80 M). Every check value equals arm64's except the `-hw` lines'
  CRC accumulator and GCM tags: without the hardware path (`Fast.a64` false) the bench runs those
  loops 16 and 4 times instead of 512 and 128, over different inputs. Their `eq=true` and the CRC
  `24616853` match, and on wasm32 each `-hw` tag equals the `-sw` one (the same code runs for both).

### Conformance & correctness

- **`make COMPARE_ARM64=1 test-wasm`**:
  - `tests/*.lean`: **48 passed, 0 failed, 4 skipped** (`ipc`, `sys`,
    `sui_snapshot`, `sui_store` require OS `fork`/`pipe`/sockets or writable
    filesystem `mkdir`). Every one of the 43 non-panic tests produced stdout
    **bit-for-bit identical** to native `arm64-macos` (and `tests/expected/`),
    covering BLS12-381, Ed25519/ZIP-215, Secp256k1/r1, BLAKE2b, BLAKE3,
    SHA-256/512, ECMH, BCS, Move VM, TLS 1.3, QUIC, Snappy, Zstd, Sui
    checkpoint/bundle/execution/user-sig verification, and all 5 panic tests
    triggered the exact expected bounds/overflow/UTF-8 panics.
  - `tests/wasm/test_leanverify.mjs`: **all assertions passed** against real
    mainnet fixtures (`data/epochs/mainnet.epochs`, checkpoints `9770` and
    `342451161`, Clock object `0x06`, wrong-anchor & tampered-byte refusals,
    4-shard parallel bundle walk, and 50-call memory hygiene stabilizing at
    16,704 KiB).
  - `client/Main.lean --all`: compiles to valid wasm32 (`WebAssembly.validate
    === true`).
- **`make test-arm64`**: **52/52** suite tests + **4/4** backend tests passing.
- **Native byte-identity check**: `leansui`, `bls12381`, and `sui_verify`
  compiled for all 4 native targets (`x86_64-linux`, `x86_64-macos`,
  `arm64-macos`, `arm64-linux` — 12 binaries total) are `cmp`-identical to
  pre-wasm baseline builds.

### Performance (`tools/bench/Bench.lean`, Apple Silicon)

Every benchmark's integrity checksum matches bit-for-bit between native arm64
and wasm32.

| Benchmark | `leanc` arm64-macos | `leanc` wasm32 (Node V8) | Official Lean (`clang -O3`) |
|---|---:|---:|---:|
| `fp-mul` (BLS12-381 `Fp`) | 19 ns | **67 ns** | 92 ns |
| `fp-sqr` (BLS12-381 `Fp`) | 19 ns | **68 ns** | — |
| `bls-cert` (chk 342451161, 125 vals) | 1.02 ms | **2.75 ms** | 3.67 ms |
| `blake2b-1m` | 1,386 MB/s | **645 MB/s** | 390 MB/s |
| `blake2b-many` (4096 × 300 B) | 984 MB/s | **517 MB/s** | 270 MB/s |
| `sha512-1m` | 1,822 MB/s | **233 MB/s** | 72 MB/s |
| `ed25519` (300 sign+verify) | 225 µs | **220 µs** | 210 µs |

### End-to-end mainnet bundle walk in `build/leanverify.wasm`

- `verify_committee_bundle` over `data/epochs/mainnet.epochs` (all **1,325
  epochs**, genesis → epoch 1324, checkpoint seq `349,585,156`, full BLS12-381
  pairing verification, single-threaded Node V8): **3,884.8 ms** (~2.93 ms per
  epoch transition), peak linear memory **16.31 MiB**, status `0`. With
  `verify_committee_bundle_part` across 4–8 Web Workers, full genesis-to-tip
  bootstrap completes in well under 1 second.
