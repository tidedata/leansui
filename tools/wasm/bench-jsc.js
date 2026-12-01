// The single-instance part of bench.mjs in the JavaScriptCore shell, the engine Safari uses: the
// modules take turns, best of N. Run from the repository root:
//
//   JSC=/System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc
//   $JSC tools/wasm/bench-jsc.js -- build/leanverify.wasm build/leanverify-simd.wasm
//
// (macOS ships that shell with the system's Safari engine; Playwright's WebKit has one too, run with
// DYLD_FRAMEWORK_PATH set to its directory.) `--only name,name` runs a subset of the cases.
let paths = arguments.slice();
let only = null;
if (paths[0] === '--only') { only = paths[1].split(','); paths = paths.slice(2); }
const u32le = (n) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const u64le = (n) => { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; };
const concat = (...a) => { const r = new Uint8Array(a.reduce((s, x) => s + x.length, 0)); let o = 0; for (const x of a) { r.set(x, o); o += x.length; } return r; };
const hexb = (h) => { const r = new Uint8Array(h.length / 2); for (let i = 0; i < r.length; i++) r[i] = parseInt(h.substr(2 * i, 2), 16); return r; };

function instance(bytes) {
  let memory;
  const ex = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
    env: {
      write_stdout: (p, l) => l, write_stderr: (p, l) => l, clock_ms: () => BigInt(Date.now()),
      random_bytes: (p, l) => { const v = new Uint8Array(memory.buffer, p, l); for (let i = 0; i < l; i++) v[i] = (Math.random() * 256) | 0; return l; },
      exit: (c) => { throw new Error(`exit(${c})`); },
    },
  }).exports;
  memory = ex.memory;
  return (op, input) => {
    const ptr = ex.alloc(input.length) >>> 0;
    new Uint8Array(memory.buffer).set(input, ptr);
    const t0 = preciseTime();
    const status = ex.run_op(op, ptr, input.length) >>> 0;
    const ms = (preciseTime() - t0) * 1000;
    ex.free(ptr, input.length);
    ex.clear_output();
    if (status !== 0) throw new Error(`op ${op}: status ${status}`);
    return ms;
  };
}

const bundle = read('data/epochs/mainnet.epochs', 'binary');
const chk161 = read('tests/fixtures/chk/342451161.chk', 'binary');
let com1304;
for (const line of read('tests/fixtures/verify/committees.jsonl').trim().split('\n')) {
  const obj = JSON.parse(line);
  if (obj.epoch !== 1304) continue;
  const parts = [u64le(1304), u32le(obj.keys.length)];
  for (let i = 0; i < obj.keys.length; i++) { parts.push(hexb(obj.keys[i])); parts.push(u64le(obj.stakes[i])); }
  com1304 = concat(...parts);
}
const walkReq = concat(new Uint8Array([0]), new Uint8Array(32), u32le(0), bundle);
const chkReq = concat(new Uint8Array([2]), u32le(com1304.length), com1304, chk161);
const chkReqNoObj = concat(new Uint8Array([0]), u32le(com1304.length), com1304, chk161);
const clockId = new Uint8Array(32); clockId[31] = 6;
const objReq = concat(new Uint8Array([0]), clockId, u64le(0xFFFFFFFFFFFFFFFFn), u32le(com1304.length), com1304, chk161);
const big = new Uint8Array(16 << 20); for (let i = 0; i < big.length; i++) big[i] = (i * 2654435761) >>> 24;

const cases = [
  ['walk', 1, walkReq, 2, 'ms'],
  ['checkpoint', 2, chkReqNoObj, 9, 'ms'],
  ['checkpoint+objects', 2, chkReq, 9, 'ms'],
  ['object', 3, objReq, 9, 'ms'],
  ['sha256-16m', 5, big, 5, 'MB/s'],
  ['blake2b-16m', 4, big, 5, 'MB/s'],
];

const mods = paths.map((p) => ({ p, call: instance(read(p, 'binary')) }));
print(`| op | ${mods.map((m) => m.p).join(' | ')} |`);
print(`|---|${mods.map(() => '---:').join('|')}|`);
for (const [name, op, req, reps, unit] of cases) {
  if (only && !only.includes(name)) continue;
  const best = mods.map(() => Infinity);
  for (let r = 0; r < reps; r++) mods.forEach((m, i) => { best[i] = Math.min(best[i], m.call(op, req)); });
  const show = best.map((ms) => unit === 'ms' ? `${ms.toFixed(1)} ms` : `${((req.length / 1e6) / (ms / 1000)).toFixed(0)} MB/s`);
  print(`| ${name} | ${show.join(' | ')} |`);
}
