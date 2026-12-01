// Shared helpers for the facts conformance runs (tools/facts/*.mjs): the leanverify.wasm host,
// the request encodings of docs/FACTS.md, and a read-only mainnet object source.
//
// The WalrusOS checkout (for @mysten/sui and the TypeScript the ops replace) is configured
// via $WALRUSOS_WEB. Nothing here signs or sends a transaction.
import { readFileSync, writeFileSync, mkdirSync } from 'node:fs';
import { createRequire } from 'node:module';
import { pathToFileURL } from 'node:url';
import path from 'node:path';

export const WEB = process.env.WALRUSOS_WEB ?? path.resolve('..', 'walrus-os', 'web');
const req = createRequire(path.join(WEB, 'package.json'));
export const sdk = async (sub) => import(pathToFileURL(req.resolve(`@mysten/sui/${sub}`)).href);
export const webModule = async (rel) => import(pathToFileURL(path.join(WEB, rel)).href);

// ------------------------------------------------------------------ the wasm host

export async function loadLean(wasmPath) {
  const bytes = readFileSync(wasmPath);
  let memory = null;
  const td = new TextDecoder();
  const { instance } = await WebAssembly.instantiate(bytes, {
    env: {
      write_stdout: (_p, len) => len >>> 0,
      write_stderr: (p, len) => {
        if (memory) process.stderr.write(td.decode(new Uint8Array(memory.buffer, p >>> 0, len >>> 0)));
        return len >>> 0;
      },
      exit: (code) => {
        throw new Error(`leanverify exit(${code >>> 0})`);
      },
    },
  });
  const ex = instance.exports;
  memory = ex.memory;
  const facts = (op, input) => {
    const ptr = ex.alloc(input.length) >>> 0;
    new Uint8Array(ex.memory.buffer, ptr, input.length).set(input);
    const t0 = performance.now();
    let status;
    try {
      status = ex.facts(op, ptr, input.length) >>> 0;
    } finally {
      ex.free(ptr, input.length);
    }
    const ms = performance.now() - t0;
    const op_ = ex.out_ptr() >>> 0;
    const ol = ex.out_len() >>> 0;
    if (RECORD && status === 0) (recorded[op] ??= []).push({ input: input.slice(), ms });
    return { status, out: new Uint8Array(ex.memory.buffer.slice(op_, op_ + ol)), ms };
  };
  return { ex, facts, size: bytes.length };
}

// FACTS_RECORD=dir: each op's answered requests (status 0), the one at the median time and the
// largest, written at exit as op<N>-median.bin / op<N>-max.bin (inputs for tools/facts/bench.mjs).
const RECORD = process.env.FACTS_RECORD ?? null;
const recorded = {};
if (RECORD) {
  process.on('exit', () => {
    mkdirSync(RECORD, { recursive: true });
    for (const [op, rs] of Object.entries(recorded)) {
      const byMs = [...rs].sort((a, b) => a.ms - b.ms);
      const bySize = [...rs].sort((a, b) => a.input.length - b.input.length);
      writeFileSync(`${RECORD}/op${op}-median.bin`, byMs[Math.floor(byMs.length / 2)].input);
      writeFileSync(`${RECORD}/op${op}-max.bin`, bySize[bySize.length - 1].input);
    }
  });
}

// ------------------------------------------------------------------ encodings

export const te = new TextEncoder();
export const td = new TextDecoder();
export const concat = (...xs) => {
  const n = xs.reduce((s, x) => s + x.length, 0);
  const o = new Uint8Array(n);
  let i = 0;
  for (const x of xs) {
    o.set(x, i);
    i += x.length;
  }
  return o;
};
export const u8 = (n) => new Uint8Array([n]);
export const u32 = (n) => {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, Number(n), true);
  return b;
};
export const u64 = (n) => {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(n), true);
  return b;
};
export const str = (s) => {
  const b = te.encode(s);
  return concat(u32(b.length), b);
};
export const hex32 = (h) => {
  const s = h.replace(/^0x/, '').padStart(64, '0');
  const o = new Uint8Array(32);
  for (let i = 0; i < 32; i++) o[i] = parseInt(s.slice(2 * i, 2 * i + 2), 16);
  return o;
};
export const toHex = (b) => '0x' + Array.from(b, (x) => x.toString(16).padStart(2, '0')).join('');
/** An object in the `Obj` form (tag 0: verified object BCS). */
export const obj0 = (objectBcs) => concat(u8(0), u32(objectBcs.length), objectBcs);
export const objList = (bcsList) => concat(u32(bcsList.length), ...bcsList.map(obj0));
export const idList = (ids) => concat(u32(ids.length), ...ids.map(hex32));

export class Reader {
  constructor(b) {
    this.b = b;
    this.i = 0;
    this.dv = new DataView(b.buffer, b.byteOffset, b.byteLength);
  }
  u8() {
    return this.b[this.i++];
  }
  u16() {
    const v = this.dv.getUint16(this.i, true);
    this.i += 2;
    return v;
  }
  u32() {
    const v = this.dv.getUint32(this.i, true);
    this.i += 4;
    return v;
  }
  u64() {
    const v = this.dv.getBigUint64(this.i, true);
    this.i += 8;
    return v;
  }
  bytes(n) {
    const v = this.b.slice(this.i, this.i + n);
    this.i += n;
    return v;
  }
  id() {
    return toHex(this.bytes(32));
  }
  lenBytes() {
    return this.bytes(this.u32());
  }
  str() {
    return td.decode(this.lenBytes());
  }
  head() {
    const id = this.id();
    const version = this.u64();
    const ownerKind = this.u8();
    const ownerAddr = this.id();
    const ownerVersion = this.u64();
    const checkedHere = this.u8();
    const checkpoint = this.u64();
    return { id, version, ownerKind, ownerAddr, ownerVersion, checkedHere, checkpoint };
  }
  get done() {
    return this.i === this.b.length;
  }
}

export const needIds = (out) => {
  const r = new Reader(out);
  const n = r.u32();
  return Array.from({ length: n }, () => r.id());
};

// ------------------------------------------------------------------ mainnet objects (read-only)

/** Object source over gRPC with a snapshot cache: every object read once, then served from it. */
export async function mainnetObjects() {
  const { SuiGrpcClient } = await sdk('grpc');
  const { normalizeSuiAddress } = await sdk('utils');
  const client = new SuiGrpcClient({ network: 'mainnet', baseUrl: 'https://fullnode.mainnet.sui.io:443' });
  const snap = new Map();
  const fetchMany = async (ids) => {
    const want = [...new Set(ids.map((x) => normalizeSuiAddress(x)))].filter((x) => !snap.has(x));
    for (let i = 0; i < want.length; i += 50) {
      const part = want.slice(i, i + 50);
      const { objects } = await client.core.getObjects({ objectIds: part, include: { content: true, objectBcs: true } });
      objects.forEach((o, k) => {
        if (o instanceof Error) snap.set(part[k], { error: o.message });
        else snap.set(part[k], { objectId: o.objectId, type: o.type, version: String(o.version), content: o.content, objectBcs: o.objectBcs, owner: o.owner });
      });
    }
    return ids.map((x) => snap.get(normalizeSuiAddress(x)));
  };
  return { client, snap, fetchMany, get: async (id) => (await fetchMany([id]))[0], clear: () => snap.clear() };
}
