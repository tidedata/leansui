#!/usr/bin/env node
// Times leanverify modules op by op, one instance on the main thread, the modules taking turns (so
// that a busy machine weighs on each the same), best of N; then the worker pool.
//
//   node tools/wasm/bench.mjs build/leanverify.wasm build/leanverify-simd.wasm [more.wasm ...]
//   node tools/wasm/bench.mjs --pool build/leanverify-simd.wasm      (the pool only)
//   node tools/wasm/bench.mjs --only walk,blake2b-16m A.wasm B.wasm    (some single-instance cases, no pool)
//
// Run from the repository root (it reads data/epochs and tests/fixtures).
import fs from 'node:fs';
import zlib from 'node:zlib';
import { createPool } from './leanverify-pool.mjs';

let args = process.argv.slice(2);
const poolOnly = args[0] === '--pool';
let only = null;
if (args[0] === '--only') { only = args[1].split(','); args = args.slice(2); }
const paths = poolOnly ? args.slice(1) : args;
const u32le = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const u64le = (n) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; };
const concat = (...a) => { const r = new Uint8Array(a.reduce((s, x) => s + x.length, 0)); let o = 0; for (const x of a) { r.set(x, o); o += x.length; } return r; };

function instance(bytes) {
  let memory;
  const ex = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
    env: {
      write_stdout: (p, l) => l, write_stderr: (p, l) => l, clock_ms: () => BigInt(Date.now()),
      random_bytes: (p, l) => { crypto.getRandomValues(new Uint8Array(memory.buffer, p, l)); return l; },
      exit: (c) => { throw new Error(`exit(${c})`); },
    },
  }).exports;
  memory = ex.memory;
  return (op, input) => {
    const ptr = ex.alloc(input.length) >>> 0;
    new Uint8Array(memory.buffer).set(input, ptr);
    const t0 = performance.now();
    const status = ex.run_op(op, ptr, input.length) >>> 0;
    const ms = performance.now() - t0;
    ex.free(ptr, input.length);
    ex.clear_output();
    if (status !== 0) throw new Error(`op ${op}: status ${status}`);
    return ms;
  };
}

const bundle = new Uint8Array(fs.readFileSync('data/epochs/mainnet.epochs'));
const chk161 = new Uint8Array(fs.readFileSync('tests/fixtures/chk/342451161.chk'));
let com1304;
for (const line of fs.readFileSync('tests/fixtures/verify/committees.jsonl', 'utf8').trim().split('\n')) {
  const obj = JSON.parse(line);
  if (obj.epoch !== 1304) continue;
  const parts = [u64le(1304), u32le(obj.keys.length)];
  for (let i = 0; i < obj.keys.length; i++) { parts.push(Buffer.from(obj.keys[i], 'hex')); parts.push(u64le(obj.stakes[i])); }
  com1304 = concat(...parts);
}
const walkReq = concat(new Uint8Array([0]), new Uint8Array(32), u32le(0), bundle);
const chkReq = concat(new Uint8Array([2]), u32le(com1304.length), com1304, chk161);
const chkReqNoObj = concat(new Uint8Array([0]), u32le(com1304.length), com1304, chk161);
const clockId = new Uint8Array(32); clockId[31] = 6;
const objReq = concat(new Uint8Array([0]), clockId, u64le(0xFFFFFFFFFFFFFFFFn), u32le(com1304.length), com1304, chk161);
const big = new Uint8Array(16 << 20); for (let i = 0; i < big.length; i++) big[i] = (i * 2654435761) >>> 24;

const cases = [
  ['walk', 'bundle walk, genesis to epoch 1324 (Op 1)', 1, walkReq, 2, 'ms'],
  ['checkpoint', 'checkpoint 342451161 with its 125-member certificate (Op 2)', 2, chkReqNoObj, 9, 'ms'],
  ['checkpoint+objects', 'checkpoint 342451161 and every output object (Op 2, flag 2)', 2, chkReq, 9, 'ms'],
  ['object', 'object 0x6 from checkpoint 342451161 (Op 3)', 3, objReq, 9, 'ms'],
  ['sha256-16m', 'sha256 of 16 MiB (Op 5)', 5, big, 5, 'MB/s'],
  ['blake2b-16m', 'blake2b-256 of 16 MiB (Op 4)', 4, big, 5, 'MB/s'],
].filter((c) => !only || only.includes(c[0])).map((c) => c.slice(1));

if (!poolOnly) {
  const mods = paths.map((p) => ({ p, bytes: fs.readFileSync(p) }));
  for (const m of mods) m.call = instance(m.bytes);
  console.log('| module | bytes | gzip -9 |');
  console.log('|---|---:|---:|');
  for (const m of mods) console.log(`| ${m.p} | ${m.bytes.length} | ${zlib.gzipSync(m.bytes, { level: 9 }).length} |`);
  console.log(`\n| op | ${mods.map((m) => m.p).join(' | ')} |`);
  console.log(`|---|${mods.map(() => '---:').join('|')}|`);
  for (const [name, op, req, reps, unit] of cases) {
    const best = mods.map(() => Infinity);
    for (let r = 0; r < reps; r++) mods.forEach((m, i) => { best[i] = Math.min(best[i], m.call(op, req)); });
    const show = best.map((ms) => unit === 'ms' ? `${ms.toFixed(1)} ms` : `${((req.length / 1e6) / (ms / 1000)).toFixed(0)} MB/s`);
    console.log(`| ${name} | ${show.join(' | ')} |`);
  }
}

// The pool: the bundle walk over 1, 2, 4, 8 workers, fed through the ring and by copies, and 16
// checkpoints with every output object.
for (const p of poolOnly ? paths : only ? [] : paths.slice(-1)) {
  const bytes = fs.readFileSync(p);
  console.log(`\npool, ${p}: best of 2 (wall time, including the copy into each worker)`);
  console.log('| workers | walk, ring | walk, copies | 16 checkpoints, ring | 16 checkpoints, copies |');
  console.log('|---:|---:|---:|---:|---:|');
  for (const size of [1, 2, 4, 8]) {
    const row = [];
    const chk = [];
    for (const ring of ['on', 'off']) {
      const pool = await createPool({ bytes, size, ring });
      let best = Infinity, bestChk = Infinity;
      for (let r = 0; r < 2; r++) {
        const w = await pool.bundleWalk(bundle);
        if (w.status !== 0) throw new Error(w.error);
        best = Math.min(best, w.ms);
        const t0 = performance.now();
        const rs = await pool.runMany(2, Array(16).fill(chkReq));
        if (rs.some((x) => x.status !== 0)) throw new Error('checkpoint');
        bestChk = Math.min(bestChk, performance.now() - t0);
      }
      pool.close();
      row.push(`${best.toFixed(0)} ms`);
      chk.push(`${bestChk.toFixed(0)} ms`);
    }
    console.log(`| ${size} | ${row[0]} | ${row[1]} | ${chk[0]} | ${chk[1]} |`);
  }
}
