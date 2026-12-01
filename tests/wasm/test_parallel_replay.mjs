#!/usr/bin/env node
// Verifies that Sui.ExecParallel (`tests/sui_exec_parallel.lean`) compiled to wasm32
// executes parallel checkpoint waves across real Node worker_threads (not serial fallback)
// and produces bit-for-bit expected output.
import fs from 'node:fs';
import assert from 'node:assert/strict';
import { createHostEnv, WasmExit } from './host_env.mjs';

const wasmPath = process.argv[2] || 'build/wasm-tests__simd/sui_exec_parallel.wasm';
const bytes = fs.readFileSync(wasmPath);
assert.equal(WebAssembly.validate(bytes), true, 'WebAssembly.validate failed');

const wasmModule = new WebAssembly.Module(bytes);
const host = createHostEnv({ wasmModule, wasmBytes: bytes, pid: 1, argv: [wasmPath] });

let forks = 0;
let waits = 0;
const origFork = host.env.worker_fork;
const origWait = host.env.worker_wait;
const chunks = [];

host.env.worker_fork = (siteId, framePtr, nLocals) => {
  forks++;
  return origFork(siteId, framePtr, nLocals);
};
host.env.worker_wait = (pid, statusOutPtr, options) => {
  waits++;
  return origWait(pid, statusOutPtr, options);
};
host.env.write_stdout = (ptr, len) => {
  const mem = new Uint8Array(host.getMemory().buffer);
  chunks.push(Buffer.from(mem.subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0))));
  return len >>> 0;
};

const instance = await WebAssembly.instantiate(wasmModule, { env: host.env });
if (!host.getMemory()) host.setMemory(instance.exports.memory);

let exitCode = 0;
try {
  instance.exports._start();
} catch (e) {
  if (e instanceof WasmExit) exitCode = e.code;
  else { await host.shutdown(); throw e; }
}
await host.shutdown();

const stdout = Buffer.concat(chunks).toString('utf8');
const expected = fs.readFileSync('tests/expected/sui_exec_parallel.txt', 'utf8');
assert.equal(exitCode, 0, `expected exit 0, got ${exitCode}`);
assert.equal(stdout, expected, 'parallel replay stdout must match expected bit-for-bit');
assert.ok(forks >= 12, `expected real multi-worker forks across fixture waves, got ${forks}`);
assert.equal(waits, forks, `expected every forked worker to be reaped (${waits} vs ${forks})`);
console.log(`ok    parallel replay wasm32: ${forks} real worker_threads forked & reaped, bit-for-bit parity across 3 mainnet checkpoints`);
