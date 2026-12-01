// Shared Node WebAssembly host environment for leanc --target wasm32 modules.
// Used by both the main runner (run.mjs) and forked worker threads (worker_fork.mjs).
import fs from 'node:fs';
import crypto from 'node:crypto';
import { Worker, MessageChannel, receiveMessageOnPort } from 'node:worker_threads';

const BROKER_URL = new URL('./io_broker.mjs', import.meta.url);
const DISK_FD_BASE = 100000;

export class WasmExit extends Error {
  constructor(code) { super(`exit(${code})`); this.code = code; }
}

const ERRNO_MAP = {
  ENOENT: -2, EINTR: -4, EIO: -5, EBADF: -9, ECHILD: -10, EAGAIN: -11,
  EWOULDBLOCK: -11, ENOMEM: -12, EACCES: -13, EEXIST: -17, ENOTDIR: -20,
  EISDIR: -21, EINVAL: -22, ENOTTY: -25, ENOSPC: -28, EPIPE: -32, ENOSYS: -38,
};

function mapFsErrno(err, fallback = -5) {
  if (!err) return 0;
  if (err.code && ERRNO_MAP[err.code] !== undefined) return ERRNO_MAP[err.code];
  return fallback;
}

function linuxOpenFlagsToNode(flags) {
  const acc = flags & 3;
  let f = acc === 0 ? fs.constants.O_RDONLY : acc === 1 ? fs.constants.O_WRONLY : fs.constants.O_RDWR;
  if (flags & 0x40) f |= fs.constants.O_CREAT;
  if (flags & 0x80) f |= fs.constants.O_EXCL;
  if (flags & 0x200) f |= fs.constants.O_TRUNC;
  if (flags & 0x400) f |= fs.constants.O_APPEND;
  return f;
}

// Parse imported memory limits from a .wasm binary's Import Section (section id 2).
export function parseImportedMemories(bytes) {
  const out = {};
  let pos = 8; // skip "\0asm" + version
  const readU32 = () => {
    let v = 0, sh = 0;
    while (pos < bytes.length) {
      const b = bytes[pos++];
      v |= (b & 0x7f) << sh;
      if (!(b & 0x80)) break;
      sh += 7;
    }
    return v >>> 0;
  };
  const readStr = () => {
    const n = readU32();
    const s = Buffer.from(bytes.subarray(pos, pos + n)).toString('utf8');
    pos += n;
    return s;
  };
  while (pos < bytes.length) {
    const id = bytes[pos++];
    const len = readU32();
    const end = pos + len;
    if (id === 2) {
      const count = readU32();
      for (let i = 0; i < count; i++) {
        const mod = readStr();
        const name = readStr();
        const kind = bytes[pos++];
        if (kind === 0) { readU32(); } // func type idx
        else if (kind === 1) { // table
          pos++; // elemtype
          const lim = bytes[pos++];
          readU32();
          if (lim & 1) readU32();
        } else if (kind === 2) { // memory
          const lim = bytes[pos++];
          const min = readU32();
          const max = (lim & 1) ? readU32() : undefined;
          const shared = (lim & 2) !== 0;
          out[`${mod}.${name}`] = { min, max, shared };
        } else if (kind === 3) { pos += 2; } // global
      }
      break;
    }
    pos = end;
  }
  return out;
}

const BROKER_IMPORTS = new Set([
  'pipe_open', 'fd_fcntl', 'sock_open', 'sock_connect', 'sock_bind', 'sock_listen',
  'sock_accept', 'sock_getsockname', 'sock_setsockopt', 'sock_send', 'sock_recv',
  'sock_sendto', 'sock_recvfrom', 'sock_close', 'sock_poll', 'dns_resolve',
  'worker_fork', 'worker_wait', 'worker_kill',
]);

export function createHostEnv(opts) {
  const {
    wasmModule,
    wasmBytes = null,
    pid = 1,
    argv = ['program'],
    existingMemory = null,
    existingShm = null,
    existingBrokerPort = null,
    existingBrokerCtrlSab = null,
    inheritedDiskFds = null,
  } = opts;

  const imports = WebAssembly.Module.imports(wasmModule);
  const importNames = new Set(imports.map((i) => i.name));
  const needsBroker = imports.some((i) => BROKER_IMPORTS.has(i.name));
  const needsShm = imports.some((i) => i.kind === 'memory' && i.name === 'shm');

  let memory = existingMemory;
  let shm = existingShm;
  if (needsShm) {
    if (!memory) {
      const parsed = wasmBytes ? parseImportedMemories(wasmBytes) : {};
      const minPages = parsed['env.memory'] ? parsed['env.memory'].min : 4;
      memory = new WebAssembly.Memory({ initial: minPages });
    }
    if (!shm) {
      const parsed = wasmBytes ? parseImportedMemories(wasmBytes) : {};
      const shmInfo = parsed['env.shm'] || { min: 1, max: 16384 };
      shm = new WebAssembly.Memory({ initial: shmInfo.min, maximum: shmInfo.max || 16384, shared: true });
    }
  }

  const memU8 = () => new Uint8Array(memory.buffer);
  const memDV = () => new DataView(memory.buffer);
  const td = new TextDecoder();
  const te = new TextEncoder();
  const sleepArr = new Int32Array(new SharedArrayBuffer(4));

  // Local synchronous disk file descriptor table (fd >= DISK_FD_BASE).
  const diskFds = new Map();
  let nextDiskFd = DISK_FD_BASE;
  if (inheritedDiskFds) {
    for (const d of inheritedDiskFds) {
      diskFds.set(d.fd, { osFd: -1, path: d.path, flags: d.flags, pos: d.pos, append: d.append });
      if (d.fd >= nextDiskFd) nextDiskFd = d.fd + 1;
    }
  }

  function ensureDiskOpen(st) {
    if (st.osFd >= 0) return st.osFd;
    const osFlags = linuxOpenFlagsToNode(st.flags & ~0x200); // never re-truncate inherited fd
    st.osFd = fs.openSync(st.path, osFlags, 0o644);
    return st.osFd;
  }

  // Lazy I/O broker connection (created on demand for main thread, or inherited in workers).
  let brokerWorker = null;
  let brokerPort = existingBrokerPort;
  let brokerCtrl = existingBrokerCtrlSab ? new Int32Array(existingBrokerCtrlSab) : null;

  function ensureBroker() {
    if (brokerPort) return;
    const sab = new SharedArrayBuffer(16);
    const { port1, port2 } = new MessageChannel();
    brokerWorker = new Worker(BROKER_URL, {
      workerData: { port: port2, ctrlSab: sab },
      transferList: [port2],
    });
    brokerPort = port1;
    brokerCtrl = new Int32Array(sab);
  }

  if (needsBroker && !brokerPort) ensureBroker();

  function brokerRpc(op, payload = {}, transfer = []) {
    ensureBroker();
    Atomics.store(brokerCtrl, 0, 0);
    brokerPort.postMessage({ op, ...payload }, transfer);
    while (Atomics.load(brokerCtrl, 0) === 0) {
      Atomics.wait(brokerCtrl, 0, 0);
    }
    let rec = receiveMessageOnPort(brokerPort);
    while (!rec) {
      Atomics.wait(sleepArr, 0, 0, 1);
      rec = receiveMessageOnPort(brokerPort);
    }
    return rec.message;
  }

  function readUtf8(ptr, len) {
    const p = ptr >>> 0, n = len >>> 0;
    return td.decode(memU8().subarray(p, p + n));
  }

  function writeStat(outBuf, st) {
    const p = outBuf >>> 0;
    memU8().fill(0, p, p + 144);
    const dv = memDV();
    dv.setUint32(p + 24, st.mode >>> 0, true);
    dv.setBigUint64(p + 48, BigInt(st.size), true);
  }

  const encodedArgv = argv.map((s) => te.encode(String(s)));

  const env = {
    write_stdout(ptr, len) {
      const slice = memU8().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0));
      fs.writeSync(1, slice);
      return len >>> 0;
    },
    write_stderr(ptr, len) {
      const slice = memU8().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0));
      fs.writeSync(2, slice);
      return len >>> 0;
    },
    clock_ms() {
      return BigInt(Date.now());
    },
    random_bytes(ptr, len) {
      const slice = memU8().subarray(ptr >>> 0, (ptr >>> 0) + (len >>> 0));
      crypto.randomFillSync(slice);
      return len >>> 0;
    },
    exit(code) {
      throw new WasmExit(code >>> 0);
    },
    input_len() { return 0; },
    input_read() { return 0; },
    output_write(_ptr, len) { return len >>> 0; },

    // ---- Filesystem ----
    fs_open(pathPtr, pathLen) {
      const p = readUtf8(pathPtr, pathLen);
      try {
        const osFd = fs.openSync(p, fs.constants.O_RDONLY);
        const fd = nextDiskFd++;
        diskFds.set(fd, { osFd, path: p, flags: 0, pos: 0, append: false });
        return fd >>> 0;
      } catch (err) {
        return (mapFsErrno(err, -2)) | 0;
      }
    },
    fs_open_flags(pathPtr, pathLen, flags, mode) {
      const p = readUtf8(pathPtr, pathLen);
      try {
        const osFlags = linuxOpenFlagsToNode(flags >>> 0);
        const osMode = (mode >>> 0) || 0o644;
        const osFd = fs.openSync(p, osFlags, osMode);
        const fd = nextDiskFd++;
        diskFds.set(fd, { osFd, path: p, flags: flags >>> 0, pos: 0, append: ((flags >>> 0) & 0x400) !== 0 });
        return fd >>> 0;
      } catch (err) {
        return (mapFsErrno(err, -2)) | 0;
      }
    },
    fs_read(fd, ptr, len) {
      const f = fd >>> 0, p = ptr >>> 0, n = len >>> 0;
      if (f >= DISK_FD_BASE) {
        const st = diskFds.get(f);
        if (!st) return -9;
        try {
          const osFd = ensureDiskOpen(st);
          const slice = memU8().subarray(p, p + n);
          const got = fs.readSync(osFd, slice, 0, n, st.pos);
          st.pos += got;
          return got | 0;
        } catch (err) {
          return mapFsErrno(err, -5) | 0;
        }
      }
      const res = brokerRpc('fd_read', { fd: f, maxLen: n });
      if (res.err !== undefined) return res.err | 0;
      const bytes = res.bytes;
      if (bytes.length > 0) memU8().set(bytes, p);
      return bytes.length | 0;
    },
    fs_write(fd, ptr, len) {
      const f = fd >>> 0, p = ptr >>> 0, n = len >>> 0;
      if (f >= DISK_FD_BASE) {
        const st = diskFds.get(f);
        if (!st) return -9;
        try {
          const osFd = ensureDiskOpen(st);
          const slice = memU8().subarray(p, p + n);
          const wrote = st.append
            ? fs.writeSync(osFd, slice, 0, n)
            : fs.writeSync(osFd, slice, 0, n, st.pos);
          if (!st.append) st.pos += wrote;
          return wrote | 0;
        } catch (err) {
          return mapFsErrno(err, -5) | 0;
        }
      }
      const copy = new Uint8Array(memU8().subarray(p, p + n));
      const res = brokerRpc('fd_write', { fd: f, data: copy }, [copy.buffer]);
      if (res.err !== undefined) return res.err | 0;
      return res.n | 0;
    },
    fs_pread(fd, ptr, len, off) {
      const f = fd >>> 0, p = ptr >>> 0, n = len >>> 0;
      const st = diskFds.get(f);
      if (!st) return -9;
      try {
        const osFd = ensureDiskOpen(st);
        const slice = memU8().subarray(p, p + n);
        return fs.readSync(osFd, slice, 0, n, Number(off)) | 0;
      } catch (err) {
        return mapFsErrno(err, -5) | 0;
      }
    },
    fs_pwrite(fd, ptr, len, off) {
      const f = fd >>> 0, p = ptr >>> 0, n = len >>> 0;
      const st = diskFds.get(f);
      if (!st) return -9;
      try {
        const osFd = ensureDiskOpen(st);
        const slice = memU8().subarray(p, p + n);
        return fs.writeSync(osFd, slice, 0, n, Number(off)) | 0;
      } catch (err) {
        return mapFsErrno(err, -5) | 0;
      }
    },
    fs_fsync(fd) {
      const st = diskFds.get(fd >>> 0);
      if (!st) return -9;
      try {
        if (st.osFd >= 0) fs.fsyncSync(st.osFd);
        return 0;
      } catch (err) {
        return mapFsErrno(err, -5) | 0;
      }
    },
    fs_ftruncate(fd, len) {
      const st = diskFds.get(fd >>> 0);
      if (!st) return -9;
      try {
        const osFd = ensureDiskOpen(st);
        fs.ftruncateSync(osFd, Number(len));
        return 0;
      } catch (err) {
        return mapFsErrno(err, -5) | 0;
      }
    },
    fs_stat(pathPtr, pathLen, outBuf) {
      const p = readUtf8(pathPtr, pathLen);
      try {
        writeStat(outBuf, fs.statSync(p));
        return 0;
      } catch (err) {
        return mapFsErrno(err, -2) | 0;
      }
    },
    fs_fstat(fd, outBuf) {
      const st = diskFds.get(fd >>> 0);
      if (!st) return -9;
      try {
        const osFd = ensureDiskOpen(st);
        writeStat(outBuf, fs.fstatSync(osFd));
        return 0;
      } catch (err) {
        return mapFsErrno(err, -5) | 0;
      }
    },
    fs_statfs(pathPtr, pathLen, outBuf) {
      const p = readUtf8(pathPtr, pathLen);
      try {
        const sf = fs.statfsSync(p);
        const o = outBuf >>> 0;
        memU8().fill(0, o, o + 120);
        const dv = memDV();
        dv.setBigUint64(o + 8, BigInt(sf.bsize), true);
        dv.setBigUint64(o + 32, BigInt(sf.bavail), true);
        return 0;
      } catch (err) {
        return mapFsErrno(err, -2) | 0;
      }
    },
    fs_unlink(pathPtr, pathLen) {
      const p = readUtf8(pathPtr, pathLen);
      try {
        fs.unlinkSync(p);
        return 0;
      } catch (err) {
        return mapFsErrno(err, -2) | 0;
      }
    },
    fs_rename(oldPtr, oldLen, newPtr, newLen) {
      const oldP = readUtf8(oldPtr, oldLen);
      const newP = readUtf8(newPtr, newLen);
      try {
        fs.renameSync(oldP, newP);
        return 0;
      } catch (err) {
        return mapFsErrno(err, -2) | 0;
      }
    },
    fs_mkdir(pathPtr, pathLen, mode) {
      const p = readUtf8(pathPtr, pathLen);
      try {
        fs.mkdirSync(p, { mode: (mode >>> 0) || 0o755 });
        return 0;
      } catch (err) {
        return mapFsErrno(err, -17) | 0;
      }
    },
    fs_lseek(fd, off, whence) {
      const st = diskFds.get(fd >>> 0);
      if (!st) return -9n;
      try {
        const o = Number(BigInt.asIntN(64, off));
        const w = whence >>> 0;
        let next = st.pos;
        if (w === 0) next = o;
        else if (w === 1) next = st.pos + o;
        else if (w === 2) next = fs.fstatSync(ensureDiskOpen(st)).size + o;
        else return -22n;
        if (next < 0) return -22n;
        st.pos = next;
        return BigInt(next);
      } catch (err) {
        return BigInt(mapFsErrno(err, -5));
      }
    },
    fs_close(fd) {
      const f = fd >>> 0;
      if (f >= DISK_FD_BASE) {
        const st = diskFds.get(f);
        if (!st) return -9;
        diskFds.delete(f);
        try { if (st.osFd >= 0) fs.closeSync(st.osFd); } catch {}
        return 0;
      }
      if (!brokerPort) return 0;
      const res = brokerRpc('fd_close', { fd: f });
      return (res.err || 0) | 0;
    },
    fs_mmap_file(fd, ptr, len, off) {
      const f = fd >>> 0, p = ptr >>> 0, n = len >>> 0;
      const st = diskFds.get(f);
      if (!st) return -9;
      try {
        const osFd = ensureDiskOpen(st);
        const target = memU8().subarray(p, p + n);
        let got = 0;
        const baseOff = Number(off);
        while (got < n) {
          const r = fs.readSync(osFd, target, got, n - got, baseOff + got);
          if (r === 0) break;
          got += r;
        }
        return 0;
      } catch (err) {
        return mapFsErrno(err, -5) | 0;
      }
    },

    // ---- Sockets & DNS ----
    sock_open(domain, type, proto) {
      const res = brokerRpc('sock_open', { domain: domain >>> 0, type: type >>> 0, proto: proto >>> 0 });
      return (res.err !== undefined ? res.err : res.fd) | 0;
    },
    sock_connect(fd, addr, port) {
      const res = brokerRpc('sock_connect', { fd: fd >>> 0, ip: addr >>> 0, port: port >>> 0 });
      return (res.err || 0) | 0;
    },
    sock_bind(fd, addr, port) {
      const res = brokerRpc('sock_bind', { fd: fd >>> 0, ip: addr >>> 0, port: port >>> 0 });
      return (res.err || 0) | 0;
    },
    sock_listen(fd, backlog) {
      const res = brokerRpc('sock_listen', { fd: fd >>> 0, backlog: backlog >>> 0 });
      return (res.err || 0) | 0;
    },
    sock_accept(fd, outMeta) {
      const res = brokerRpc('sock_accept', { fd: fd >>> 0 });
      if (res.err !== undefined) return res.err | 0;
      if (outMeta >>> 0) {
        const dv = memDV();
        dv.setUint32(outMeta >>> 0, res.ip >>> 0, true);
        dv.setUint32((outMeta >>> 0) + 4, res.port >>> 0, true);
      }
      return res.fd | 0;
    },
    sock_getsockname(fd, outMeta) {
      const res = brokerRpc('sock_getsockname', { fd: fd >>> 0 });
      if (res.err) return res.err | 0;
      if (outMeta >>> 0) {
        const dv = memDV();
        dv.setUint32(outMeta >>> 0, res.ip >>> 0, true);
        dv.setUint32((outMeta >>> 0) + 4, res.port >>> 0, true);
      }
      return 0;
    },
    sock_setsockopt(fd, level, opt, val0, val1) {
      const res = brokerRpc('sock_setsockopt', {
        fd: fd >>> 0, level: level >>> 0, opt: opt >>> 0, val0, val1,
      });
      return (res.err || 0) | 0;
    },
    sock_send(fd, ptr, len) {
      const p = ptr >>> 0, n = len >>> 0;
      const copy = new Uint8Array(memU8().subarray(p, p + n));
      const res = brokerRpc('fd_write', { fd: fd >>> 0, data: copy }, [copy.buffer]);
      if (res.err !== undefined) return res.err | 0;
      return res.n | 0;
    },
    sock_recv(fd, ptr, len) {
      const p = ptr >>> 0, n = len >>> 0;
      const res = brokerRpc('fd_read', { fd: fd >>> 0, maxLen: n });
      if (res.err !== undefined) return res.err | 0;
      if (res.bytes.length > 0) memU8().set(res.bytes, p);
      return res.bytes.length | 0;
    },
    sock_sendto(fd, ptr, len, addr, port) {
      const p = ptr >>> 0, n = len >>> 0;
      const copy = new Uint8Array(memU8().subarray(p, p + n));
      const res = brokerRpc('sock_sendto', {
        fd: fd >>> 0, data: copy, ip: addr >>> 0, port: port >>> 0,
      }, [copy.buffer]);
      if (res.err !== undefined) return res.err | 0;
      return res.n | 0;
    },
    sock_recvfrom(fd, ptr, len, outMeta) {
      const p = ptr >>> 0, n = len >>> 0;
      const res = brokerRpc('fd_read', { fd: fd >>> 0, maxLen: n });
      if (res.err !== undefined) return res.err | 0;
      if (res.bytes.length > 0) memU8().set(res.bytes, p);
      if (outMeta >>> 0) {
        const dv = memDV();
        dv.setUint32(outMeta >>> 0, (res.ip || 0) >>> 0, true);
        dv.setUint32((outMeta >>> 0) + 4, (res.port || 0) >>> 0, true);
      }
      return res.bytes.length | 0;
    },
    sock_close(fd) {
      return env.fs_close(fd);
    },
    sock_poll(fd, events, timeoutMs) {
      const res = brokerRpc('sock_poll', {
        fd: fd >>> 0, events: events >>> 0, timeoutMs: timeoutMs | 0,
      });
      return res.revents | 0;
    },
    dns_resolve(hostPtr, hostLen, outIp4) {
      const host = readUtf8(hostPtr, hostLen);
      const res = brokerRpc('dns_resolve', { host });
      if (res.err) return res.err | 0;
      if (outIp4 >>> 0) memDV().setUint32(outIp4 >>> 0, res.ip >>> 0, true);
      return 0;
    },

    // ---- Pipes, fcntl, sleep, workers, CLI args ----
    pipe_open(outFdsPtr) {
      const res = brokerRpc('pipe_open', {});
      if (res.err) return res.err | 0;
      const dv = memDV();
      dv.setUint32(outFdsPtr >>> 0, res.rdFd >>> 0, true);
      dv.setUint32((outFdsPtr >>> 0) + 4, res.wrFd >>> 0, true);
      return 0;
    },
    fd_fcntl(fd, cmd, arg) {
      const f = fd >>> 0;
      if (f >= DISK_FD_BASE) return 0;
      const res = brokerRpc('fd_fcntl', { fd: f, cmd: cmd >>> 0, arg: arg >>> 0 });
      return res.res | 0;
    },
    sleep_ms(ms) {
      const d = ms >>> 0;
      if (d > 0) Atomics.wait(sleepArr, 0, 0, d);
      return 0;
    },
    worker_fork(siteId, _framePtr, _nLocals) {
      const memSnapshot = new Uint8Array(memory.buffer.slice(0));
      const openDiskFds = [];
      for (const [fdNum, st] of diskFds.entries()) {
        openDiskFds.push({ fd: fdNum, path: st.path, flags: st.flags, pos: st.pos, append: st.append });
      }
      const res = brokerRpc('worker_fork', {
        wasmModule,
        memSnapshot,
        shm,
        siteId: siteId >>> 0,
        argv,
        openDiskFds,
      }, [memSnapshot.buffer]);
      return BigInt(res.pid);
    },
    worker_wait(targetPid, statusOutPtr, options) {
      const res = brokerRpc('worker_wait', { targetPid, options: options >>> 0 });
      if ((statusOutPtr >>> 0) !== 0 && res.pid > 0n) {
        memDV().setUint32(statusOutPtr >>> 0, res.status >>> 0, true);
      }
      return BigInt(res.pid);
    },
    worker_kill(targetPid, sig) {
      const res = brokerRpc('worker_kill', { targetPid, sig: sig >>> 0 });
      return (res.err || 0) | 0;
    },
    proc_getpid() {
      return pid >>> 0;
    },
    proc_argc() {
      return encodedArgv.length >>> 0;
    },
    proc_argv(idx, ptr, cap) {
      const i = idx >>> 0;
      if (i >= encodedArgv.length) return 0;
      const b = encodedArgv[i];
      if ((cap >>> 0) === 0) return b.length >>> 0;
      const take = Math.min(b.length, cap >>> 0);
      memU8().set(b.subarray(0, take), ptr >>> 0);
      return take >>> 0;
    },
  };

  if (needsShm) {
    env.memory = memory;
    env.shm = shm;
  }

  return {
    env,
    setMemory(m) { memory = m; },
    getMemory() { return memory; },
    notifyWorkerExit(code) {
      for (const st of diskFds.values()) {
        try { if (st.osFd >= 0) fs.closeSync(st.osFd); } catch {}
      }
      diskFds.clear();
      if (brokerPort) {
        brokerRpc('worker_exit', { code: code >>> 0 });
        try { brokerPort.close(); } catch {}
      }
    },
    async shutdown() {
      for (const st of diskFds.values()) {
        try { if (st.osFd >= 0) fs.closeSync(st.osFd); } catch {}
      }
      diskFds.clear();
      if (brokerWorker) {
        try { brokerRpc('shutdown', {}); } catch {}
        try { brokerPort.close(); } catch {}
        await brokerWorker.terminate();
        brokerWorker = null;
      }
    },
  };
}
