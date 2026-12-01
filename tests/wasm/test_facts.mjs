#!/usr/bin/env node
// The facts ops of leanverify.wasm (ops 20-31, docs/FACTS.md) offline, on recorded mainnet bytes:
//
//   node tests/wasm/test_facts.mjs build/leanverify.wasm
//
// * tests/fixtures/objverify: WalrusOS's Genesis Computer and its Vault with their light proofs
//   (SUIOV001, committee 1326). Ops 20, 21 and 29 read them as verified bytes (tag 0 / form 0) and
//   as proofs checked in the same call (tag 1 / form 1): the same facts, and the proof's
//   checkpoint; a flipped byte in a proof is refused.
// * tests/fixtures/facts/deepbook.json: one mainnet snapshot of the three DeepBook pools (every
//   object op 24 read) and what WalrusOS's TypeScript (chain/deepbook.ts planMintSwap) planned from
//   the same bytes: op 24 must plan the same route, WAL out and floor.
// Run from the repository root.
import fs from 'node:fs';
import assert from 'node:assert/strict';

const wasmPath = process.argv[2] ?? 'build/leanverify.wasm';
const bytes = fs.readFileSync(wasmPath);
let memory;
const ex = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
  env: {
    write_stdout: (_p, l) => l,
    write_stderr: (_p, l) => l,
    clock_ms: () => BigInt(Date.now()),
    random_bytes: (p, l) => { crypto.getRandomValues(new Uint8Array(memory.buffer, p, l)); return l; },
    exit: (c) => { throw new Error(`exit(${c})`); },
  },
}).exports;
memory = ex.memory;
const td = new TextDecoder();
const te = new TextEncoder();
const concat = (...a) => { const r = new Uint8Array(a.reduce((s, x) => s + x.length, 0)); let o = 0; for (const x of a) { r.set(x, o); o += x.length; } return r; };
const u8 = (n) => new Uint8Array([n]);
const u32 = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const lenp = (b) => concat(u32(b.length), b);
const hex = (b) => Buffer.from(b).toString('hex');
const unhex = (h) => new Uint8Array(Buffer.from(h.replace(/^0x/, '').padStart(64, '0'), 'hex'));
function facts(op, input) {
  const ptr = ex.alloc(input.length) >>> 0;
  new Uint8Array(memory.buffer).set(input, ptr);
  const t0 = performance.now();
  const status = ex.facts(op, ptr, input.length) >>> 0;
  const ms = performance.now() - t0;
  ex.free(ptr, input.length);
  const out = new Uint8Array(memory.buffer.slice(ex.out_ptr() >>> 0, (ex.out_ptr() >>> 0) + (ex.out_len() >>> 0)));
  ex.clear_output();
  return { status, out, ms };
}
const dv = (b) => new DataView(b.buffer, b.byteOffset, b.byteLength);
const head = (o) => ({ id: hex(o.subarray(0, 32)), version: dv(o).getBigUint64(32, true), checkedHere: o[81], checkpoint: dv(o).getBigUint64(82, true) });

const WALRUSOS = unhex('0x75e5db3ffac98562781cb57b2039ab6bb8de4038168f4d2457a82cc4fca72916');
const fx = 'tests/fixtures/objverify';
const tc = fs.readFileSync(`${fx}/committee_1326.bin`);
const bundle = (name, obj) => concat(te.encode('SUIOV001'), u8(4), lenp(tc), lenp(fs.readFileSync(`${fx}/${name}/checkpoint.pb`)),
  lenp(new Uint8Array(0)), lenp(new Uint8Array(0)), lenp(fs.readFileSync(`${fx}/${name}/effects.bcs`)), lenp(obj));
const obj = (name) => new Uint8Array(fs.readFileSync(`${fx}/${name}/object.bcs`));
let n = 0;
const ok = (what) => { n++; console.log(`ok  ${what}`); };

// ops 20 and 21: the same facts from verified bytes and from a proof checked in the call
for (const [op, name, what] of [[20, 'computer', 'Computer'], [21, 'vault', 'Vault']]) {
  const o = obj(name);
  const a = facts(op, concat(WALRUSOS, u8(0), lenp(o)));
  assert.equal(a.status, 0, `op ${op} tag 0: ${td.decode(a.out)}`);
  const b = facts(op, concat(WALRUSOS, u8(1), lenp(bundle(name, o))));
  assert.equal(b.status, 0, `op ${op} tag 1: ${td.decode(b.out)}`);
  const ha = head(a.out);
  const hb = head(b.out);
  assert.equal(ha.checkedHere, 0);
  assert.equal(hb.checkedHere, 1);
  assert.ok(hb.checkpoint > 0n);
  assert.equal(hex(a.out.subarray(0, 81)), hex(b.out.subarray(0, 81)), 'same object head');
  assert.equal(hex(a.out.subarray(90)), hex(b.out.subarray(90)), 'same facts');
  ok(`op ${op} ${what} 0x${ha.id.slice(0, 8)}… v${ha.version}: the same facts from bytes (${a.ms.toFixed(2)} ms) and from its proof checked in the call (checkpoint ${hb.checkpoint}, ${b.ms.toFixed(1)} ms)`);
  // a flipped byte in the proven object, or the wrong package, is refused
  const bad = new Uint8Array(o);
  bad[bad.length - 9] ^= 1;
  const r = facts(op, concat(WALRUSOS, u8(1), lenp(bundle(name, bad))));
  assert.equal(r.status, 2);
  const w = facts(op, concat(new Uint8Array(32), u8(0), lenp(o)));
  assert.equal(w.status, 2);
  ok(`op ${op} refuses a tampered proof ("${td.decode(r.out).slice(0, 50)}…") and another package ("${td.decode(w.out).slice(0, 40)}…")`);
}
{
  // the Computer: serial 1, "Genesis", its vault
  const r = facts(20, concat(WALRUSOS, u8(0), lenp(obj('computer'))));
  const o = r.out;
  const vault = hex(o.subarray(90, 122));
  const serial = dv(o).getBigUint64(122, true);
  const nl = dv(o).getUint32(130, true);
  const nm = td.decode(o.subarray(134, 134 + nl));
  assert.equal(serial, 1n);
  assert.equal(nm, 'Genesis');
  const v = facts(21, concat(WALRUSOS, u8(0), lenp(obj('vault'))));
  assert.equal(hex(v.out.subarray(0, 32)), vault, 'the Computer names this Vault');
  assert.equal(hex(v.out.subarray(90, 122)), hex(o.subarray(0, 32)), 'the Vault names this Computer');
  ok(`op 20/21: Computer #${serial} "${nm}" and its Vault name each other`);
}

// op 29: effects as bytes and from the proof
for (const name of ['computer', 'vault', 'blob']) {
  const eff = new Uint8Array(fs.readFileSync(`${fx}/${name}/effects.bcs`));
  const a = facts(29, concat(u8(0), lenp(eff)));
  assert.equal(a.status, 0, td.decode(a.out));
  const b = facts(29, concat(u8(1), lenp(bundle(name, obj(name)))));
  assert.equal(b.status, 0, td.decode(b.out));
  // same bytes but the checkpoint (form 1 names it)
  const msgLen = dv(a.out).getUint32(15, true);
  const at = 19 + msgLen;
  assert.equal(dv(a.out).getBigUint64(at, true), 0n);
  assert.ok(dv(b.out).getBigUint64(at, true) > 0n);
  assert.equal(hex(a.out.subarray(0, at)), hex(b.out.subarray(0, at)));
  assert.equal(hex(a.out.subarray(at + 8)), hex(b.out.subarray(at + 8)));
  assert.equal(a.out[1], 1, 'success');
  assert.equal(a.out[at + 8], 2, 'V2, changed objects read');
  const r = facts(29, concat(u8(0), lenp(eff.subarray(0, eff.length - 1))));
  assert.ok(r.status !== 0 || r.out[at + 8] === 0);
  ok(`op 29 ${name} transaction: the same effects facts from bytes (${a.ms.toFixed(3)} ms) and from the proof (checkpoint ${dv(b.out).getBigUint64(at, true)}); a cut copy reads as status only`);
}

// op 24: the recorded DeepBook snapshot
{
  const snap = JSON.parse(fs.readFileSync('tests/fixtures/facts/deepbook.json', 'utf8'));
  const req = new Uint8Array(Buffer.from(snap.request, 'base64'));
  const want = JSON.parse(snap.typescript);
  const r = facts(24, req);
  assert.equal(r.status, 0, td.decode(r.out));
  const o = r.out;
  const route = o[0] === 0 ? 'direct' : 'via-usdc';
  const g = (i) => dv(o).getBigUint64(i, true).toString();
  assert.equal(route, want.route);
  assert.equal(g(1), want.suiIn);
  assert.equal(g(9), want.walOut);
  assert.equal(g(17), want.minWalOut);
  assert.equal(g(25), want.suiLeft);
  assert.equal(g(33), want.usdcLeft);
  let best = Infinity;
  for (let i = 0; i < 20; i++) best = Math.min(best, facts(24, req).ms);
  ok(`op 24 on the recorded pools (${want.objects} objects, ${req.length} bytes): ${route} ${want.suiIn} MIST → ${want.walOut} WAL units, floor ${want.minWalOut}, as WalrusOS's planMintSwap (best ${best.toFixed(2)} ms)`);
  // one byte of one order changed: refused (strict BCS) or a different answer, never the same
  const bad = new Uint8Array(req);
  bad[bad.length - 200] ^= 0x80;
  const rb = facts(24, bad);
  assert.ok(rb.status !== 0 || hex(rb.out) !== hex(o));
  ok(`op 24 on a snapshot with one byte changed: ${rb.status === 0 ? 'a different plan' : `status ${rb.status} (${td.decode(rb.out).slice(0, 50)})`}`);
}

// op 31 and op 30 on small inputs
{
  const owner = concat(u8(0), new Uint8Array(32).fill(7));
  const r = facts(31, lenp(owner));
  assert.equal(r.status, 0);
  assert.equal(r.out[0], 0);
  assert.equal(facts(31, lenp(concat(owner, u8(0)))).status, 2);
  assert.equal(facts(30, concat(u8(9))).status, 1);
  ok('op 31 reads an address owner and refuses trailing bytes; op 30 refuses an unknown mode');
}
console.log(`${n} facts checks passed (${wasmPath}, ${bytes.length} bytes)`);
