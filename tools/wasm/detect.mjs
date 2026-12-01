// What the engine offers a leanverify module, and which build to load (docs/WASM.md, "Which module a
// host loads"). Works in browsers, in Web Workers and in Node.

// (module (func (result v128) (v128.const i64x2 0 0))): valid exactly where SIMD128 is.
const SIMD_PROBE = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic, version
  0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7b, // type section: () -> v128
  0x03, 0x02, 0x01, 0x00, // function section
  0x0a, 0x16, 0x01, 0x14, 0x00, 0xfd, 0x0c, // code: v128.const
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0x0b,
]);

export function hasSimd() {
  try { return WebAssembly.validate(SIMD_PROBE); } catch { return false; }
}

// A SharedArrayBuffer the workers can read: browsers give one only to cross-origin isolated pages
// (COOP: same-origin and COEP: require-corp); Node always does.
export function hasSharedMemory() {
  if (typeof SharedArrayBuffer !== 'function' || typeof Atomics !== 'object') return false;
  if (typeof globalThis.crossOriginIsolated === 'boolean') return globalThis.crossOriginIsolated;
  return typeof process === 'object' && !!process.versions?.node;
}

export function cores() {
  if (typeof navigator === 'object' && navigator.hardwareConcurrency) return navigator.hardwareConcurrency;
  return 4;
}

// { simd, sharedMemory, cores, module }: `module` is the file to load, given the two builds' names.
export function detect(names = { simd: 'leanverify-simd.wasm', plain: 'leanverify.wasm' }) {
  const simd = hasSimd();
  return { simd, sharedMemory: hasSharedMemory(), cores: cores(), module: simd ? names.simd : names.plain };
}
