// Forked child worker thread entrypoint for leanc --target wasm32.
// Restores the parent's private linear memory snapshot, attaches to shared Memory 1 (env.shm)
// and the I/O broker, and resumes execution at `__leanc_fork_resume(siteId)`.
import { workerData } from 'node:worker_threads';
import { createHostEnv, WasmExit } from './host_env.mjs';

const {
  wasmModule,
  memSnapshot,
  shm,
  siteId,
  pid,
  brokerPort,
  brokerCtrlSab,
  argv,
  openDiskFds,
} = workerData;

const snapPages = Math.ceil(memSnapshot.byteLength / 65536);
const childMem = new WebAssembly.Memory({ initial: snapPages });

const host = createHostEnv({
  wasmModule,
  pid,
  argv,
  existingMemory: childMem,
  existingShm: shm,
  existingBrokerPort: brokerPort,
  existingBrokerCtrlSab: brokerCtrlSab,
  inheritedDiskFds: openDiskFds,
});

const instance = await WebAssembly.instantiate(wasmModule, { env: host.env });
// Copy parent's exact linear memory snapshot AFTER active data-segment init.
new Uint8Array(childMem.buffer).set(memSnapshot);

let exitCode = 0;
try {
  instance.exports.__leanc_fork_resume(siteId);
} catch (e) {
  if (e instanceof WasmExit) {
    exitCode = e.code;
  } else {
    process.stderr.write(`[wasm child pid=${pid} trap] ${e && e.stack ? e.stack : e}\n`);
    exitCode = 1;
  }
}

host.notifyWorkerExit(exitCode);
process.exit(exitCode);
