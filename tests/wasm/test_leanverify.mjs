#!/usr/bin/env node
// End-to-end test of build/leanverify.wasm with minimal browser-compatible env imports (zero fs/sockets).
import fs from 'node:fs';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';

const wasmPath = process.argv[2] || 'build/leanverify.wasm';
const wasmBytes = fs.readFileSync(wasmPath);
assert.equal(WebAssembly.validate(wasmBytes), true, 'WebAssembly.validate failed');

const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
const impNames = imports.map((i) => i.name).sort();
assert.deepEqual(impNames, ['exit', 'write_stderr', 'write_stdout'],
  `leanverify.wasm must keep minimal 3 browser imports, got: ${impNames.join(', ')}`);
for (const imp of imports) {
  assert.equal(imp.module, 'env');
  assert.equal(imp.kind, 'function');
}

let memory = null;
const memU8 = () => new Uint8Array(memory.buffer);
const td = new TextDecoder();

class WasmExit extends Error {
  constructor(code) { super(`exit(${code})`); this.code = code; }
}

const instance = await WebAssembly.instantiate(mod, {
  env: {
    write_stdout(ptr, len) { return len >>> 0; },
    write_stderr(ptr, len) {
      const msg = td.decode(memU8().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));
      process.stderr.write('[leanverify stderr] ' + msg);
      return len >>> 0;
    },
    exit(code) { throw new WasmExit(code >>> 0); },
  },
});

const ex = instance.exports;
memory = ex.memory;

function callOp(fn, inputBuf) {
  const ptr = ex.alloc(inputBuf.length);
  assert.ok(ptr !== 0, 'alloc returned 0');
  if (inputBuf.length > 0) memU8().set(inputBuf, ptr >>> 0);
  const status = fn(ptr >>> 0, inputBuf.length >>> 0) >>> 0;
  ex.free(ptr >>> 0, inputBuf.length >>> 0);
  const outPtr = ex.out_ptr() >>> 0;
  const outLen = ex.out_len() >>> 0;
  const out = new Uint8Array(memU8().subarray(outPtr, outPtr + outLen)); // copy
  return { status, out };
}

function u32le(n) { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; }
function u64le(n) { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; }
function concat(...arrs) {
  const total = arrs.reduce((s, a) => s + a.length, 0);
  const r = new Uint8Array(total);
  let o = 0;
  for (const a of arrs) { r.set(a, o); o += a.length; }
  return r;
}
const hex = (b) => Buffer.from(b).toString('hex');

// 1. SHA-256 and BLAKE2b-256
{
  const msg = Buffer.from('abc');
  const s = callOp(ex.sha256, msg);
  assert.equal(s.status, 0);
  assert.equal(hex(s.out), crypto.createHash('sha256').update(msg).digest('hex'));

  const b2 = callOp(ex.blake2b_256, msg);
  assert.equal(b2.status, 0);
  assert.equal(hex(b2.out), 'bddd813c634239723171ef3fee98579b94964e3bb1cb3e427262c8c068d52319');

  // Via run_op dispatcher
  const s2 = callOp((p, l) => ex.run_op(5, p, l), Buffer.alloc(0));
  assert.equal(s2.status, 0);
  assert.equal(hex(s2.out), crypto.createHash('sha256').update(Buffer.alloc(0)).digest('hex'));
  const bad = callOp((p, l) => ex.run_op(99, p, l), Buffer.alloc(0));
  assert.equal(bad.status, 1);
  console.log('ok  hashes (sha256, blake2b_256, run_op)');
}

// 2. Committee bundle walk from genesis (real mainnet.epochs, BLS12-381 pairing verified)
const bundle = fs.readFileSync('data/epochs/mainnet.epochs');
let comEpoch0, comEpoch1;
{
  // mode 0, maxSteps=1 walks genesis + entry 0 -> epoch 1 committee
  const t0 = performance.now();
  const req1 = concat(new Uint8Array([0]), new Uint8Array(32), u32le(1), bundle);
  const r1 = callOp(ex.verify_committee_bundle, req1);
  const dt1 = performance.now() - t0;
  assert.equal(r1.status, 0, `bundle walk failed: ${td.decode(r1.out)}`);
  const dv = new DataView(r1.out.buffer, r1.out.byteOffset, r1.out.byteLength);
  const finalEpoch = dv.getBigUint64(0, true);
  const lastSeq = dv.getBigUint64(8, true);
  const lastDigest = r1.out.subarray(16, 48);
  const verifiedCount = dv.getUint32(48, true);
  comEpoch1 = r1.out.subarray(52);
  assert.equal(finalEpoch, 1n);
  assert.equal(lastSeq, 9769n);
  assert.equal(verifiedCount, 2); // genesis + entry 0
  console.log(`ok  verify_committee_bundle genesis->epoch 1 (seq=${lastSeq}, ${verifiedCount} BLS certs, ${dt1.toFixed(1)} ms)`);

  // Wrong anchor digest MUST be refused
  const badAnchor = new Uint8Array(32); badAnchor[0] = 0x42;
  const rBad = callOp(ex.verify_committee_bundle, concat(new Uint8Array([0]), badAnchor, u32le(1), bundle));
  assert.equal(rBad.status, 2, 'wrong anchor must be refused');
  console.log(`ok  verify_committee_bundle refused wrong anchor: "${td.decode(rBad.out)}"`);

  // Tampered bundle byte MUST be refused
  const badBundle = new Uint8Array(bundle);
  badBundle[100] ^= 0xFF;
  const rTamper = callOp(ex.verify_committee_bundle, concat(new Uint8Array([0]), new Uint8Array(32), u32le(1), badBundle));
  assert.equal(rTamper.status, 2, 'tampered bundle must be refused');
  console.log(`ok  verify_committee_bundle refused tampered bundle: "${td.decode(rTamper.out)}"`);
}

// 3. Parallel bundle walk shards (verify_committee_bundle_part over entries [0, 8), 4 shards)
{
  const t0 = performance.now();
  let totalChecked = 0;
  for (let p = 0; p < 4; p++) {
    const req = concat(new Uint8Array(32), u32le(0), u32le(8), u32le(p), u32le(4), bundle);
    const r = callOp(ex.verify_committee_bundle_part, req);
    assert.equal(r.status, 0, `shard ${p} failed: ${td.decode(r.out)}`);
    const dv = new DataView(r.out.buffer, r.out.byteOffset, r.out.byteLength);
    totalChecked += dv.getUint32(0, true);
  }
  const dt = performance.now() - t0;
  assert.equal(totalChecked, 9); // genesis + 8 entries
  console.log(`ok  verify_committee_bundle_part (4 shards, 9 BLS certs verified in ${dt.toFixed(1)} ms)`);
}

// 4. Verify mainnet checkpoint 9770.chk under the verified epoch 1 committee (with BLS12-381 + output objects!)
{
  const chk9770 = fs.readFileSync('tests/fixtures/chk/9770.chk');
  const t0 = performance.now();
  // flags = 2 (verify output objects too)
  const req = concat(new Uint8Array([2]), u32le(comEpoch1.length), comEpoch1, chk9770);
  const r = callOp(ex.verify_checkpoint, req);
  const dt = performance.now() - t0;
  assert.equal(r.status, 0, `verify_checkpoint 9770 failed: ${td.decode(r.out)}`);
  const dv = new DataView(r.out.buffer, r.out.byteOffset, r.out.byteLength);
  const epoch = dv.getBigUint64(0, true);
  const seq = dv.getBigUint64(8, true);
  const txCount = dv.getUint32(88, true);
  const outObjCount = dv.getUint32(92, true);
  assert.equal(epoch, 1n);
  assert.equal(seq, 9770n);
  console.log(`ok  verify_checkpoint 9770 (epoch=${epoch}, seq=${seq}, txs=${txCount}, outObjs=${outObjCount}, ${dt.toFixed(2)} ms)`);

  // Tamper 1 byte in checkpoint 9770 -> MUST be refused!
  const tampered = new Uint8Array(chk9770);
  tampered[tampered.length - 5] ^= 0x01;
  const rBad = callOp(ex.verify_checkpoint, concat(new Uint8Array([2]), u32le(comEpoch1.length), comEpoch1, tampered));
  assert.equal(rBad.status, 2, 'tampered checkpoint must be refused');
  console.log(`ok  verify_checkpoint refused tampered 9770: "${td.decode(rBad.out)}"`);
}

// 5. Verify checkpoint 342451160.chk & 342451161.chk (epoch 1304, 7.6 MB checkpoint!) + verify_output_object
{
  // Load epoch 1304 committee from verify/committees.jsonl, OR walk from epoch 1300 in bundle!
  // Let's get epoch 1304 directly from tests/fixtures/verify/committees.jsonl to also test trusted mode + checkpoint 342451161!
  const lines = fs.readFileSync('tests/fixtures/verify/committees.jsonl', 'utf8').trim().split('\n');
  let com1304;
  for (const line of lines) {
    const obj = JSON.parse(line);
    if (obj.epoch === 1304) {
      const parts = [u64le(1304), u32le(obj.keys.length)];
      for (let i = 0; i < obj.keys.length; i++) {
        parts.push(Buffer.from(obj.keys[i], 'hex'));
        parts.push(u64le(obj.stakes[i]));
      }
      com1304 = concat(...parts);
    }
  }
  assert.ok(com1304, 'epoch 1304 committee not found');

  const chk161 = fs.readFileSync('tests/fixtures/chk/342451161.chk');
  const t0 = performance.now();
  const r = callOp(ex.verify_checkpoint, concat(new Uint8Array([2]), u32le(com1304.length), com1304, chk161));
  const dt = performance.now() - t0;
  assert.equal(r.status, 0, `verify_checkpoint 342451161 failed: ${td.decode(r.out)}`);
  const dv = new DataView(r.out.buffer, r.out.byteOffset, r.out.byteLength);
  assert.equal(dv.getBigUint64(0, true), 1304n);
  assert.equal(dv.getBigUint64(8, true), 342451161n);
  const outObjs = dv.getUint32(92, true);
  console.log(`ok  verify_checkpoint 342451161 (epoch=1304, outObjs=${outObjs}, ${dt.toFixed(2)} ms)`);

  // Verify Clock object (0x0000...0006) is an authenticated output object of checkpoint 342451161!
  const clockId = new Uint8Array(32);
  clockId[31] = 0x06;
  const anyVer = u64le(0xFFFFFFFFFFFFFFFFn);
  const objReq = concat(new Uint8Array([0]), clockId, anyVer, u32le(com1304.length), com1304, chk161);
  const ro = callOp(ex.verify_output_object, objReq);
  assert.equal(ro.status, 0, `verify_output_object Clock failed: ${td.decode(ro.out)}`);
  const odv = new DataView(ro.out.buffer, ro.out.byteOffset, ro.out.byteLength);
  const objVer = odv.getBigUint64(80, true);
  const objDigest = ro.out.subarray(88, 120);
  const objBcsLen = odv.getUint32(120, true);
  const objBcs = ro.out.subarray(124, 124 + objBcsLen);
  assert.equal(objBcs.length, objBcsLen);
  assert.ok(objBcsLen > 32, 'expected valid BCS Object bytes');
  console.log(`ok  verify_output_object 0x06 (Clock v=${objVer}, bcs=${objBcsLen}B, digest=${hex(objDigest).slice(0, 16)}...)`);

  // Exact version match works, wrong version returns ERR_NOT_FOUND (3)
  const roExact = callOp(ex.verify_output_object, concat(new Uint8Array([0]), clockId, u64le(objVer), u32le(com1304.length), com1304, chk161));
  assert.equal(roExact.status, 0);
  const roMiss = callOp(ex.verify_output_object, concat(new Uint8Array([0]), clockId, u64le(objVer + 1n), u32le(com1304.length), com1304, chk161));
  assert.equal(roMiss.status, 3, 'wrong version must return ERR_NOT_FOUND');

  // Tamper a byte inside chk161 -> verify_output_object MUST refuse with ERR_REFUSED (2)
  const badChk = new Uint8Array(chk161);
  badChk[badChk.length - 20] ^= 0x80;
  const roTamper = callOp(ex.verify_output_object, concat(new Uint8Array([0]), clockId, anyVer, u32le(com1304.length), com1304, badChk));
  assert.equal(roTamper.status, 2, 'tampered checkpoint must be refused by verify_output_object');
  console.log(`ok  verify_output_object refused tampered checkpoint: "${td.decode(roTamper.out)}"`);
}

// 7. Light-mode object verification (Op 7, SUIOV001) + live committee advance (Op 8, SUICA001)
{
  const fx = 'tests/fixtures/objverify';
  const lenp = (b) => concat(u32le(b.length), b);
  const magic = (m) => new Uint8Array(Buffer.from(m, 'ascii'));
  const frameMsg = (out) => {
    const code = out[0];
    const n = new DataView(out.buffer, out.byteOffset, out.byteLength).getUint32(1, true);
    return `${code}: ${td.decode(out.subarray(5, 5 + n))}`;
  };
  // Committee for epoch 1324 straight from the verified bundle (one-entry shard), as SUITC001.
  const nEntries = 1324;
  const shard = callOp(ex.verify_committee_bundle_part,
    concat(new Uint8Array(32), u32le(nEntries - 1), u32le(nEntries), u32le(0), u32le(1), bundle));
  assert.equal(shard.status, 0, `shard failed: ${td.decode(shard.out)}`);
  const sdv = new DataView(shard.out.buffer, shard.out.byteOffset, shard.out.byteLength);
  assert.equal(sdv.getBigUint64(12, true), 1324n);
  const com = shard.out.subarray(60);
  const tc1324 = concat(magic('SUITC001'), shard.out.subarray(12, 60), com.subarray(8));
  // Advance 1324 -> 1325 -> 1326 with real end-of-epoch checkpoints (protobuf).
  let tc = tc1324;
  for (const e of [1324, 1325]) {
    const pb = fs.readFileSync(`${fx}/eoe_${e}.pb`);
    const r = callOp(ex.advance_committee, concat(magic('SUICA001'), new Uint8Array([1]), lenp(tc), lenp(pb), lenp(new Uint8Array(0))));
    assert.equal(r.status, 0, `advance ${e} failed: ${r.status === 2 ? frameMsg(r.out) : td.decode(r.out)}`);
    tc = r.out;
  }
  assert.equal(hex(tc), hex(fs.readFileSync(`${fx}/committee_1326.bin`)), 'advanced committee must equal fixture');
  // Replaying an end-of-epoch checkpoint for the wrong epoch is refused.
  {
    const pb = fs.readFileSync(`${fx}/eoe_1324.pb`);
    const r = callOp(ex.advance_committee, concat(magic('SUICA001'), new Uint8Array([1]), lenp(tc), lenp(pb), lenp(new Uint8Array(0))));
    assert.equal(r.status, 2, 'wrong-epoch advance must be refused');
    console.log(`ok  advance_committee refused wrong epoch: "${frameMsg(r.out)}"`);
  }
  console.log('ok  advance_committee 1324 -> 1326 (matches committee_1326.bin)');

  const ids = {
    computer: '9ca5cd4b906a533ede9945dc5c3c3f1f2212b8d7dc9eabe9dd6a7c6e2e811e41',
    vault: 'af54',
  };
  for (const name of ['computer', 'vault', 'blob']) {
    const ck = fs.readFileSync(`${fx}/${name}/checkpoint.pb`);
    const eff = fs.readFileSync(`${fx}/${name}/effects.bcs`);
    const obj = fs.readFileSync(`${fx}/${name}/object.bcs`);
    const req = (o, c = ck, flags = 4, tail = new Uint8Array(0)) => concat(magic('SUIOV001'), new Uint8Array([flags]),
      lenp(tc), lenp(c), lenp(new Uint8Array(0)), lenp(new Uint8Array(0)), lenp(eff), lenp(o), tail);
    const t0 = performance.now();
    const r = callOp(ex.verify_object_light, req(obj));
    const dt = performance.now() - t0;
    assert.equal(r.status, 0, `${name}: ${r.status === 2 ? frameMsg(r.out) : td.decode(r.out)}`);
    const dv = new DataView(r.out.buffer, r.out.byteOffset, r.out.byteLength);
    const id = hex(r.out.subarray(0, 32));
    const ver = dv.getBigUint64(32, true);
    const seq = dv.getBigUint64(72, true);
    if (name === 'computer') {
      assert.equal(id, ids.computer);
      assert.equal(ver, 1115932447n);
      assert.equal(seq, 350343518n);
    }
    if (name === 'vault') assert.ok(id.startsWith(ids.vault));
    console.log(`ok  verify_object_light ${name} 0x${id.slice(0, 8)}… v${ver} @ checkpoint ${seq} (${dt.toFixed(1)} ms)`);
    // Expected id + version pinned by the caller.
    const pin = concat(r.out.subarray(0, 32), u64le(ver));
    assert.equal(callOp(ex.verify_object_light, req(obj, ck, 4 | 1 | 2, pin)).status, 0);
    const wrongVer = concat(r.out.subarray(0, 32), u64le(ver + 1n));
    assert.equal(callOp(ex.verify_object_light, req(obj, ck, 4 | 1 | 2, wrongVer)).status, 2, 'wrong version must be refused');
    // One flipped byte in the object, or in the checkpoint, is refused.
    const badObj = new Uint8Array(obj); badObj[badObj.length - 9] ^= 0x01;
    const rb = callOp(ex.verify_object_light, req(badObj));
    assert.equal(rb.status, 2, 'tampered object must be refused');
    const badCk = new Uint8Array(ck); badCk[badCk.length - 40] ^= 0x01;
    const rc = callOp(ex.verify_object_light, req(obj, badCk));
    assert.equal(rc.status, 2, 'tampered checkpoint must be refused');
    console.log(`ok  verify_object_light ${name} refused tampering: object "${frameMsg(rb.out)}", checkpoint "${frameMsg(rc.out)}"`);
  }
}

// 6. Memory reuse hygiene: 50 calls to sha256 without growing linear memory
{
  const payload = crypto.randomBytes(8192);
  callOp(ex.sha256, payload); // warm up
  const before = memory.buffer.byteLength;
  for (let i = 0; i < 50; i++) {
    const r = callOp(ex.sha256, payload);
    assert.equal(r.status, 0);
  }
  const after = memory.buffer.byteLength;
  assert.equal(after, before, `linear memory grew unexpectedly: ${before} -> ${after}`);
  ex.clear_output();
  console.log(`ok  memory hygiene (50 calls, linear memory steady at ${after / 1024} KiB)`);
}

console.log('ALL leanverify.wasm TESTS PASSED!');
