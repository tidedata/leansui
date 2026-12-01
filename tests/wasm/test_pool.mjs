#!/usr/bin/env node
// tools/wasm/leanverify-pool.mjs against one instance on the main thread, for each module given
// (build/leanverify.wasm, build/leanverify-simd.wasm): the whole mainnet bundle walked by 4 workers
// must end where Op 1 ends (same epoch, checkpoint, digest and committee bytes), in both ways of
// feeding the workers (the SharedArrayBuffer ring and posted copies); tampered input must be refused;
// checkpoints and objects verified 8 at a time must give the single instance's bytes.
import fs from 'node:fs';
import assert from 'node:assert/strict';
import { createPool } from '../../tools/wasm/leanverify-pool.mjs';
import { detect } from '../../tools/wasm/detect.mjs';

const td = new TextDecoder();
const u32le = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const u64le = (n) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; };
const concat = (...a) => { const r = new Uint8Array(a.reduce((s, x) => s + x.length, 0)); let o = 0; for (const x of a) { r.set(x, o); o += x.length; } return r; };
const same = (a, b) => a.length === b.length && Buffer.compare(Buffer.from(a), Buffer.from(b)) === 0;

function single(bytes) {
  let memory;
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
    env: {
      write_stdout: (p, l) => l, write_stderr: (p, l) => l, clock_ms: () => BigInt(Date.now()),
      random_bytes: (p, l) => { crypto.getRandomValues(new Uint8Array(memory.buffer, p, l)); return l; },
      exit: (c) => { throw new Error(`exit(${c})`); },
    },
  });
  const ex = inst.exports;
  memory = ex.memory;
  return (op, input) => {
    const ptr = ex.alloc(input.length) >>> 0;
    new Uint8Array(memory.buffer).set(input, ptr);
    const status = ex.run_op(op, ptr, input.length) >>> 0;
    ex.free(ptr, input.length);
    const p = ex.out_ptr() >>> 0, l = ex.out_len() >>> 0;
    return { status, out: new Uint8Array(memory.buffer).slice(p, p + l) };
  };
}

const d = detect();
console.log(`engine: simd ${d.simd}, shared memory ${d.sharedMemory}, ${d.cores} cores, would load ${d.module}`);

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
const chkReq = concat(new Uint8Array([2]), u32le(com1304.length), com1304, chk161);
const clockId = new Uint8Array(32); clockId[31] = 6;
const objReq = concat(new Uint8Array([0]), clockId, u64le(0xFFFFFFFFFFFFFFFFn), u32le(com1304.length), com1304, chk161);
const badChk = new Uint8Array(chk161); badChk[badChk.length - 5] ^= 1;
const badChkReq = concat(new Uint8Array([2]), u32le(com1304.length), com1304, badChk);

for (const path of process.argv.slice(2)) {
  const bytes = new Uint8Array(fs.readFileSync(path));
  const call = single(bytes);
  let t0 = performance.now();
  const walk = call(1, concat(new Uint8Array([0]), new Uint8Array(32), u32le(0), bundle));
  const walkMs = performance.now() - t0;
  assert.equal(walk.status, 0, td.decode(walk.out));
  const wdv = new DataView(walk.out.buffer);
  const want = { epoch: wdv.getBigUint64(0, true), sequence: wdv.getBigUint64(8, true), digest: walk.out.slice(16, 48),
    count: wdv.getUint32(48, true), committee: walk.out.slice(52) };
  const chkOne = call(2, chkReq);
  const objOne = call(3, objReq);
  assert.equal(chkOne.status, 0, td.decode(chkOne.out));
  assert.equal(objOne.status, 0, td.decode(objOne.out));
  console.log(`${path}: one instance walks ${want.count} certificates to epoch ${want.epoch} in ${walkMs.toFixed(0)} ms`);

  for (const ring of ['on', 'off']) {
    const pool = await createPool({ bytes, size: 4, ring });
    t0 = performance.now();
    const w = await pool.bundleWalk(bundle);
    const ms = performance.now() - t0;
    assert.equal(w.status, 0, w.error);
    assert.equal(w.checked, want.count);
    assert.equal(w.final.epoch, want.epoch);
    assert.equal(w.final.sequence, want.sequence);
    assert.ok(same(w.final.digest, want.digest), 'final digest');
    assert.ok(same(w.final.committee, want.committee), 'final committee bytes');
    console.log(`ok  ${pool.mode}: 4 workers walk the bundle to the same epoch ${w.final.epoch} committee in ${ms.toFixed(0)} ms`);

    const bad = new Uint8Array(bundle); bad[bundle.length >> 1] ^= 0x10;
    const wb = await pool.bundleWalk(bad);
    assert.notEqual(wb.status, 0, 'a tampered bundle must be refused');
    const badAnchor = new Uint8Array(32); badAnchor[0] = 0x42;
    const wa = await pool.bundleWalk(bundle, { anchor: badAnchor });
    assert.equal(wa.status, 2, 'a wrong genesis anchor must be refused');
    console.log(`ok  ${pool.mode}: refused a tampered bundle (part ${wb.part}: "${wb.error}") and a wrong anchor`);

    const rs = await pool.runMany(2, Array(8).fill(chkReq));
    for (const r of rs) { assert.equal(r.status, 0); assert.ok(same(r.out, chkOne.out), 'checkpoint result bytes'); }
    const os = await pool.runMany(3, Array(8).fill(objReq));
    for (const r of os) { assert.equal(r.status, 0); assert.ok(same(r.out, objOne.out), 'object result bytes'); }
    const rb = await pool.run(2, badChkReq);
    assert.equal(rb.status, 2, 'a tampered checkpoint must be refused');
    console.log(`ok  ${pool.mode}: 8 checkpoints and 8 objects at once, the single instance's bytes; tampered checkpoint refused`);
    pool.close();
  }
}
