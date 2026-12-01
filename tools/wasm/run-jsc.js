// tests/wasm/run.mjs for the JavaScriptCore shell (the engine Safari uses): runs a leanc wasm32 module's
// _start, its output on stdout. From the repository root:
//
//   /System/Library/Frameworks/JavaScriptCore.framework/Versions/Current/Helpers/jsc tools/wasm/run-jsc.js -- build/kernels.wasm
//
// The shell's print ends every call with a newline, so output is collected and printed by lines.
const path = arguments[0];
const bytes = read(path, 'binary');
let memory = null;
let pending = '';
const emit = (ptr, len) => {
  const v = new Uint8Array(memory.buffer, ptr >>> 0, len >>> 0);
  let s = '';
  for (let i = 0; i < v.length; i++) s += String.fromCharCode(v[i]);
  pending += decodeURIComponent(escape(s));
  const lines = pending.split('\n');
  pending = lines.pop();
  for (const l of lines) print(l);
  return len >>> 0;
};
const fds = new Map();
let nextFd = 10;
const env = {
  write_stdout: emit,
  write_stderr: emit,
  clock_ms: () => BigInt(Date.now()),
  random_bytes(ptr, len) {
    const v = new Uint8Array(memory.buffer, ptr >>> 0, len >>> 0);
    for (let i = 0; i < v.length; i++) v[i] = (Math.random() * 256) | 0;
    return len >>> 0;
  },
  exit(code) { throw { exitCode: code >>> 0 }; },
  fs_open(p, l) {
    const v = new Uint8Array(memory.buffer, p >>> 0, l >>> 0);
    let name = '';
    for (let i = 0; i < v.length; i++) name += String.fromCharCode(v[i]);
    try { const fd = nextFd++; fds.set(fd, { data: read(name, 'binary'), pos: 0 }); return fd; } catch (e) { return 0xFFFFFFFF; }
  },
  fs_read(fd, ptr, len) {
    const st = fds.get(fd >>> 0);
    if (!st) return 0xFFFFFFFF;
    const n = Math.min(len >>> 0, st.data.length - st.pos);
    if (n > 0) { new Uint8Array(memory.buffer).set(st.data.subarray(st.pos, st.pos + n), ptr >>> 0); st.pos += n; }
    return n >>> 0;
  },
  fs_close(fd) { fds.delete(fd >>> 0); return 0; },
};
const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes), { env });
memory = inst.exports.memory;
try {
  inst.exports._start();
} catch (e) {
  if (e && e.exitCode !== undefined) { if (pending) print(pending); if (e.exitCode) throw new Error(`exit(${e.exitCode})`); }
  else throw e;
}
if (pending) print(pending);
