// A pool of leanverify instances, one per Web Worker (or Node worker thread), for verifying in
// parallel: a committee bundle's epochs split over the workers (Op 6), checkpoints and objects one
// per worker at a time (Ops 2, 3, 7). See docs/WASM.md, "Worker pool".
//
//   import { createPool } from './leanverify-pool.mjs';
//   const pool = await createPool({ bytes, size: 8 });           // or { module } or { url }
//   const walk = await pool.bundleWalk(bundleBytes);              // { status, checked, final, ... }
//   const r = await pool.run(2, checkpointRequest);               // { status, out, ms }
//   pool.close();
//
// With a SharedArrayBuffer (Node; a cross-origin isolated page) requests go through a ring in shared
// memory: a bundle is written there once and every worker copies it from there into its own linear
// memory. Without one each request is posted to its worker (a structured-clone copy per worker).
// Every instance has its own memory and allocator: leanc's runtime keeps its free lists and reference
// counts without atomics, so instances share no heap.

import { RING } from './leanverify-ring.mjs';
import { hasSharedMemory, cores } from './detect.mjs';

const isNode = typeof process === 'object' && !!process.versions?.node && typeof window === 'undefined';
const td = new TextDecoder();

async function spawn(url) {
  if (isNode) {
    const { Worker } = await import('node:worker_threads');
    const w = new Worker(url);
    return { w, on: (fn) => w.on('message', fn), post: (m, t) => w.postMessage(m, t || []), kill: () => w.terminate() };
  }
  const w = new Worker(url, { type: 'module' });
  return { w, on: (fn) => { w.onmessage = (e) => fn(e.data); }, post: (m, t) => w.postMessage(m, t || []), kill: () => w.terminate() };
}

const u32 = (dv, o, v) => dv.setUint32(o, v >>> 0, true);

export async function createPool(opts = {}) {
  let module = opts.module;
  if (!module) {
    const bytes = opts.bytes || new Uint8Array(await (await fetch(opts.url)).arrayBuffer());
    module = await WebAssembly.compile(bytes);
  }
  const size = Math.max(1, opts.size || cores());
  const useRing = opts.ring === 'off' ? false : opts.ring === 'on' ? true : hasSharedMemory();
  const arenaBytes = opts.arenaBytes || 32 << 20;
  const workerUrl = opts.workerUrl || new URL('./leanverify-worker.mjs', import.meta.url);
  const pool = new Pool(module, size, useRing, arenaBytes, workerUrl, opts.onLog || null);
  await pool.start();
  return pool;
}

class Pool {
  constructor(module, size, useRing, arenaBytes, workerUrl, onLog) {
    this.module = module;
    this.size = size;
    this.mode = useRing ? 'ring' : 'copy';
    this.workerUrl = workerUrl;
    this.onLog = onLog;
    this.workers = [];
    this.idle = [];        // copy mode: workers with nothing to do
    this.waiting = [];     // jobs not yet in a slot (ring) or with a worker (copy)
    this.pending = new Map(); // id -> { resolve, reject, worker }
    this.nextId = 1;
    if (useRing) {
      this.sab = new SharedArrayBuffer(RING.arena0 + arenaBytes);
      this.ctl = new Int32Array(this.sab, 0, RING.ctlWords);
      this.bytes = new Uint8Array(this.sab);
      this.top = RING.arena0; // bump pointer of the arena
      this.live = 0;          // shared regions and jobs that still use the arena
    }
  }

  async start() {
    const ready = [];
    for (let i = 0; i < this.size; i++) ready.push(this.addWorker(i));
    await Promise.all(ready);
  }

  async addWorker(i) {
    const h = await spawn(this.workerUrl);
    h.index = i;
    this.workers[i] = h;
    let ok;
    const up = new Promise((r) => { ok = r; });
    h.on((m) => this.onMessage(h, m, ok));
    h.post({ t: 'init', module: this.module, ring: this.sab || null });
    return up;
  }

  onMessage(h, m, ok) {
    if (m.t === 'ready') {
      if (this.mode === 'copy') { this.idle.push(h); this.pump(); }
      ok();
    } else if (m.t === 'log') {
      if (this.onLog) this.onLog(m.msg);
    } else if (m.t === 'done') {
      const p = this.pending.get(m.id);
      this.pending.delete(m.id);
      if (m.slot >= 0) {
        Atomics.store(this.ctl, RING.slot0 + m.slot * RING.slotWords + RING.state, RING.free);
        this.release();
      } else {
        this.idle.push(h);
      }
      if (p) p.resolve({ status: m.status, out: m.out, ms: m.ms });
      this.pump();
    } else if (m.t === 'dead') {
      // a trap in this instance: fail the job it was running and start a fresh instance in its place
      const p = this.pending.get(m.id);
      this.pending.delete(m.id);
      if (m.slot >= 0) {
        Atomics.store(this.ctl, RING.slot0 + m.slot * RING.slotWords + RING.state, RING.free);
        this.release();
      }
      if (p) p.reject(new Error(`leanverify trapped: ${m.msg}`));
      h.kill();
      this.addWorker(h.index).then(() => this.pump());
    }
  }

  // A region of the arena holding `bytes` for any number of jobs (ring mode), or the bytes themselves.
  share(bytes) {
    if (this.mode !== 'ring') return { bytes };
    const off = this.alloc(bytes.length);
    if (off < 0) return { bytes };
    this.bytes.set(bytes, off);
    this.live++;
    return { off, len: bytes.length };
  }

  unshare(h) { if (h.off !== undefined) this.release(); }

  alloc(n) {
    const off = (this.top + 7) & ~7;
    if (off + n > this.bytes.length) return -1;
    this.top = off + n;
    return off;
  }

  release() {
    if (--this.live === 0) this.top = RING.arena0;
  }

  // Runs op on `header ++ data` (data: Uint8Array or a handle from share) on whichever worker is free.
  run(op, header, data) {
    if (data === undefined) { data = header; header = new Uint8Array(0); }
    const id = this.nextId++;
    return new Promise((resolve, reject) => {
      this.waiting.push({ id, op, header, data, resolve, reject });
      this.pump();
    });
  }

  pump() {
    while (this.waiting.length) {
      const j = this.waiting[0];
      if (this.mode === 'ring' && !j.data.bytes) {
        const s = this.freeSlot();
        if (s < 0) return;
        let data = j.data;
        if (data instanceof Uint8Array) {
          const h = this.share(data);
          if (h.bytes) { this.waiting.shift(); this.copyJob(j, h.bytes); continue; } // the arena is full
          data = h;
          j.ownsData = true;
        }
        const hoff = this.alloc(j.header.length);
        if (hoff < 0) {
          this.waiting.shift();
          const copy = this.bytes.slice(data.off, data.off + data.len);
          if (j.ownsData) this.release();
          this.copyJob(j, copy);
          continue;
        }
        this.bytes.set(j.header, hoff);
        this.waiting.shift();
        if (!j.ownsData) this.live++; // the job holds the header region until it is done
        const b = RING.slot0 + s * RING.slotWords;
        this.ctl[b + RING.op] = j.op;
        this.ctl[b + RING.id] = j.id;
        this.ctl[b + RING.hdrOff] = hoff;
        this.ctl[b + RING.hdrLen] = j.header.length;
        this.ctl[b + RING.dataOff] = data.off;
        this.ctl[b + RING.dataLen] = data.len;
        this.pending.set(j.id, j);
        Atomics.store(this.ctl, b + RING.state, RING.ready);
        Atomics.add(this.ctl, RING.seq, 1);
        Atomics.notify(this.ctl, RING.seq);
      } else {
        if (this.mode === 'ring') { this.waiting.shift(); this.copyJob(j, j.data.bytes); continue; }
        if (!this.idle.length) return;
        this.waiting.shift();
        this.copyJob(j, j.data.bytes || j.data);
      }
    }
  }

  // Posts the request itself to an idle worker (copy mode, or a request too large for the arena).
  copyJob(j, data) {
    if (this.mode === 'ring') {
      // ring workers do not read messages while they wait on the ring: run it on a worker of its own
      this.oneOff(j, data);
      return;
    }
    const h = this.idle.shift();
    j.worker = h;
    this.pending.set(j.id, j);
    h.post({ t: 'job', id: j.id, op: j.op, parts: [j.header, data] });
  }

  async oneOff(j, data) {
    const h = await spawn(this.workerUrl);
    h.on((m) => {
      if (m.t === 'ready') h.post({ t: 'job', id: j.id, op: j.op, parts: [j.header, data] });
      else if (m.t === 'done') { h.kill(); j.resolve({ status: m.status, out: m.out, ms: m.ms }); }
      else if (m.t === 'dead') { h.kill(); j.reject(new Error(m.msg)); }
    });
    h.post({ t: 'init', module: this.module, ring: null });
  }

  freeSlot() {
    for (let s = 0; s < RING.slots; s++) {
      const b = RING.slot0 + s * RING.slotWords;
      if (Atomics.load(this.ctl, b + RING.state) === RING.free) return s;
    }
    return -1;
  }

  // Op 6 over `parts` workers: every epoch's certificate checked under the committee before it, the
  // epochs dealt out by index. All parts must pass for the walk to pass.
  async bundleWalk(bundle, { anchor = new Uint8Array(32), first = 0, stop = 0, parts = this.size } = {}) {
    const t0 = performance.now();
    const data = bundle.off !== undefined || bundle.bytes ? bundle : this.share(bundle);
    const jobs = [];
    for (let part = 0; part < parts; part++) {
      const hdr = new Uint8Array(48);
      hdr.set(anchor, 0);
      const dv = new DataView(hdr.buffer);
      u32(dv, 32, first); u32(dv, 36, stop); u32(dv, 40, part); u32(dv, 44, parts);
      jobs.push(this.run(6, hdr, data));
    }
    const rs = await Promise.all(jobs);
    if (data !== bundle) this.unshare(data);
    const ms = performance.now() - t0;
    for (let part = 0; part < parts; part++) {
      if (rs[part].status !== 0) return { status: rs[part].status, error: td.decode(rs[part].out), part, ms };
    }
    let checked = 0, pairings = 0, committees = 0;
    for (const r of rs) {
      const dv = new DataView(r.out.buffer, r.out.byteOffset, r.out.byteLength);
      checked += dv.getUint32(0, true); pairings += dv.getUint32(4, true); committees += dv.getUint32(8, true);
    }
    const o = rs[0].out;
    let final = null;
    if (o.length >= 60) {
      const dv = new DataView(o.buffer, o.byteOffset, o.byteLength);
      final = { epoch: dv.getBigUint64(12, true), sequence: dv.getBigUint64(20, true), digest: o.slice(28, 60), committee: o.slice(60) };
    }
    return { status: 0, checked, pairings, committees, final, ms, partMs: rs.map((r) => r.ms) };
  }

  // Any op over many requests, as many at once as there are workers; results in request order.
  runMany(op, requests) { return Promise.all(requests.map((r) => this.run(op, r))); }

  close() {
    if (this.ctl) { Atomics.store(this.ctl, RING.stop, 1); Atomics.add(this.ctl, RING.seq, 1); Atomics.notify(this.ctl, RING.seq); }
    for (const h of this.workers) h.kill();
    this.workers = [];
  }
}
