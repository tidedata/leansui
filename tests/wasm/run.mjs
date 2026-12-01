#!/usr/bin/env node
// Node WebAssembly runner for leanc --target wasm32 modules.
// Usage: node tests/wasm/run.mjs <module.wasm> [args...]
import fs from 'node:fs';
import { createHostEnv, WasmExit } from './host_env.mjs';

const wasmPath = process.argv[2];
if (!wasmPath) {
  process.stderr.write('usage: node tests/wasm/run.mjs <module.wasm> [args...]\n');
  process.exit(2);
}

const bytes = fs.readFileSync(wasmPath);
if (!WebAssembly.validate(bytes)) {
  process.stderr.write(`WebAssembly.validate failed for ${wasmPath}\n`);
  process.exit(2);
}

const wasmModule = new WebAssembly.Module(bytes);
const host = createHostEnv({
  wasmModule,
  wasmBytes: bytes,
  pid: 1,
  argv: process.argv.slice(2),
});

const instance = await WebAssembly.instantiate(wasmModule, { env: host.env });
if (!host.getMemory()) host.setMemory(instance.exports.memory);

let exitCode = 0;
try {
  instance.exports._start();
} catch (e) {
  if (e instanceof WasmExit) {
    exitCode = e.code;
  } else {
    await host.shutdown();
    throw e;
  }
}

await host.shutdown();
process.exit(exitCode);
