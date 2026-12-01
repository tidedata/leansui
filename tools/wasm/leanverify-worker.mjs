// One leanverify instance in a Web Worker (or a Node worker thread), for leanverify-pool.mjs.
//
// Jobs reach it in one of two ways:
// * ring: the pool's SharedArrayBuffer holds the request bytes and 64 job slots; the worker claims a
//   slot with Atomics.compareExchange and copies the bytes straight from the shared buffer into its
//   own linear memory (the only copy), then posts the result;
// * copy: the request comes in the message itself (no SharedArrayBuffer: a page that is not cross-
//   origin isolated).
// Each instance has its own linear memory and allocator; nothing in it is shared.

import { RING } from './leanverify-ring.mjs';

const isNode = typeof process === 'object' && !!process.versions?.node && typeof self === 'undefined';
let port;
if (isNode) {
  const wt = await import('node:worker_threads');
  port = wt.parentPort;
} else {
  port = self;
}
const post = (msg, transfer) => port.postMessage(msg, transfer || []);
const onMessage = (fn) => {
  if (isNode) port.on('message', fn);
  else port.onmessage = (e) => fn(e.data);
};

class WasmExit extends Error {
  constructor(code) { super(`exit(${code})`); this.code = code; }
}

let ex = null;
let memory = null;
const td = new TextDecoder();
const mem8 = () => new Uint8Array(memory.buffer);

function instantiate(module) {
  const env = {
    write_stdout(ptr, len) { return len >>> 0; },
    write_stderr(ptr, len) {
      const msg = td.decode(mem8().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));
      post({ t: 'log', msg });
      return len >>> 0;
    },
    clock_ms() { return BigInt(Date.now()); },
    random_bytes(ptr, len) {
      crypto.getRandomValues(mem8().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0)));
      return len >>> 0;
    },
    exit(code) { throw new WasmExit(code >>> 0); },
  };
  const inst = new WebAssembly.Instance(module, { env });
  ex = inst.exports;
  memory = ex.memory;
}

// Runs op on the request made of `parts` (Uint8Arrays, laid out one after the other in linear memory).
function runOp(op, parts) {
  let len = 0;
  for (const p of parts) len += p.length;
  const ptr = ex.alloc(len) >>> 0;
  if (ptr === 0) return { status: 255, out: new TextEncoder().encode('alloc failed') };
  const m = mem8();
  let o = ptr;
  for (const p of parts) { m.set(p, o); o += p.length; }
  const t0 = performance.now();
  const status = ex.run_op(op, ptr, len) >>> 0; // a trap throws: see `guarded`
  const ms = performance.now() - t0;
  ex.free(ptr, len);
  const op_ = ex.out_ptr() >>> 0, ol = ex.out_len() >>> 0;
  const out = mem8().slice(op_, op_ + ol);
  ex.clear_output();
  return { status, out, ms };
}

// A panic or a trap leaves this instance in no known state: report it and stop; the pool starts a
// fresh instance in this one's place.
function guarded(id, slot, op, parts) {
  try {
    return runOp(op, parts);
  } catch (e) {
    post({ t: 'dead', id, slot, msg: String((e && e.message) || e) });
    return null;
  }
}

function ringLoop(sab) {
  const ctl = new Int32Array(sab, 0, RING.ctlWords);
  const bytes = new Uint8Array(sab);
  for (;;) {
    const seq = Atomics.load(ctl, RING.seq);
    if (Atomics.load(ctl, RING.stop) !== 0) return;
    let took = false;
    for (let s = 0; s < RING.slots; s++) {
      const b = RING.slot0 + s * RING.slotWords;
      if (Atomics.compareExchange(ctl, b + RING.state, RING.ready, RING.taken) !== RING.ready) continue;
      took = true;
      const op = ctl[b + RING.op], id = ctl[b + RING.id];
      const hdr = bytes.subarray(ctl[b + RING.hdrOff], ctl[b + RING.hdrOff] + ctl[b + RING.hdrLen]);
      const body = bytes.subarray(ctl[b + RING.dataOff], ctl[b + RING.dataOff] + ctl[b + RING.dataLen]);
      const r = guarded(id, s, op, [hdr, body]);
      Atomics.store(ctl, b + RING.state, RING.done);
      if (!r) return;
      post({ t: 'done', id, slot: s, status: r.status, out: r.out, ms: r.ms }, [r.out.buffer]);
    }
    if (!took) Atomics.wait(ctl, RING.seq, seq);
  }
}

onMessage((msg) => {
  if (msg.t === 'init') {
    instantiate(msg.module);
    post({ t: 'ready' });
    if (msg.ring) ringLoop(msg.ring); // returns when the pool sets the stop word
  } else if (msg.t === 'job') {
    const r = guarded(msg.id, -1, msg.op, msg.parts);
    if (!r) return;
    post({ t: 'done', id: msg.id, slot: -1, status: r.status, out: r.out, ms: r.ms }, [r.out.buffer]);
  } else if (msg.t === 'close') {
    if (isNode) process.exit(0);
    else self.close();
  }
});
