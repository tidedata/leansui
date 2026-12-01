// Event-loop I/O broker worker for leanc --target wasm32 modules.
// Bridges synchronous Wasm host imports (via MessagePort + Atomics.wait/notify)
// to Node's async net, dgram, dns, in-memory POSIX pipes, and worker_threads fork/wait.
import net from 'node:net';
import dgram from 'node:dgram';
import dns from 'node:dns';
import { Worker, MessageChannel, workerData } from 'node:worker_threads';

const WORKER_FORK_URL = new URL('./worker_fork.mjs', import.meta.url);

const ERRNO_MAP = {
  ENOENT: -2, EINTR: -4, EIO: -5, EBADF: -9, ECHILD: -10, EAGAIN: -11,
  EWOULDBLOCK: -11, ENOMEM: -12, EACCES: -13, EEXIST: -17, ENOTDIR: -20,
  EISDIR: -21, EINVAL: -22, ENOTTY: -25, ENOSPC: -28, EPIPE: -32, ENOSYS: -38,
  EAFNOSUPPORT: -97, EADDRINUSE: -98, EADDRNOTAVAIL: -99, ENETUNREACH: -101,
  ECONNABORTED: -103, ECONNRESET: -104, ENOTCONN: -107, ETIMEDOUT: -110,
  ECONNREFUSED: -111, EHOSTUNREACH: -113, ENOTFOUND: -2, EAI_AGAIN: -11,
};

function mapErrno(err, fallback = -5) {
  if (!err) return 0;
  if (err.code && ERRNO_MAP[err.code] !== undefined) return ERRNO_MAP[err.code];
  return fallback;
}

function ipU32ToStr(ip) {
  const u = ip >>> 0;
  return `${(u >>> 24) & 255}.${(u >>> 16) & 255}.${(u >>> 8) & 255}.${u & 255}`;
}

function ipStrToU32(s) {
  if (!s) return 0;
  const clean = s.startsWith('::ffff:') ? s.slice(7) : s;
  const parts = clean.split('.');
  if (parts.length !== 4) return 0;
  let out = 0;
  for (let i = 0; i < 4; i++) {
    const n = Number(parts[i]);
    if (!Number.isInteger(n) || n < 0 || n > 255) return 0;
    out = ((out << 8) | n) >>> 0;
  }
  return out >>> 0;
}

// Per-process state (pid 1 = main thread, pid >= 1000 = forked worker threads).
const procs = new Map();
let nextPid = 1000;
let nextHandleId = 1;

function createProc(pid, parentPid) {
  const p = {
    pid,
    parentPid,
    nextFd: 10,
    fds: new Map(), // fdNum -> { handle, end? ('r'|'w'), nonblock: false, rcvTimeoMs: 0, sndTimeoMs: 0 }
    children: new Set(),
    waiters: [], // { targetPid, reply }
    exited: false,
    status: 0,
    reaped: false,
    worker: null,
    ports: new Set(),
  };
  procs.set(pid, p);
  return p;
}

const mainProc = createProc(1, 0);

function allocFd(proc, entry) {
  let fd = proc.nextFd;
  while (proc.fds.has(fd) || fd < 3) fd++;
  proc.nextFd = fd + 1;
  proc.fds.set(fd, entry);
  return fd;
}

function makeReplier(port, ctrl) {
  return (msg, transfer = []) => {
    try {
      port.postMessage(msg, transfer);
    } catch {
      // Port may already be closed if worker terminated.
    }
    Atomics.store(ctrl, 0, 1);
    Atomics.notify(ctrl, 0, 1);
  };
}

// ---------------- Pipes ----------------
function createPipeHandle() {
  return {
    id: nextHandleId++,
    kind: 'pipe',
    readRefs: 1,
    writeRefs: 1,
    chunks: [],
    totalBytes: 0,
    readWaiters: [], // { maxLen, reply }
    pollWaiters: [], // { events, timer, reply }
  };
}

function pipeDrain(pipe, maxLen) {
  const take = Math.min(maxLen, pipe.totalBytes);
  const out = Buffer.allocUnsafe(take);
  let off = 0;
  while (off < take) {
    const head = pipe.chunks[0];
    const need = take - off;
    if (head.length <= need) {
      head.copy(out, off);
      off += head.length;
      pipe.chunks.shift();
    } else {
      head.copy(out, off, 0, need);
      pipe.chunks[0] = head.subarray(need);
      off += need;
    }
  }
  pipe.totalBytes -= take;
  return out;
}

function wakePipeReaders(pipe) {
  while (pipe.readWaiters.length > 0 && (pipe.totalBytes > 0 || pipe.writeRefs === 0)) {
    const w = pipe.readWaiters.shift();
    if (w.timer) clearTimeout(w.timer);
    if (pipe.totalBytes > 0) {
      const buf = pipeDrain(pipe, w.maxLen);
      w.reply({ bytes: buf });
    } else {
      w.reply({ bytes: Buffer.alloc(0) });
    }
  }
  if (pipe.totalBytes > 0 || pipe.writeRefs === 0) {
    wakePollers(pipe, 1);
  }
}

// ---------------- Poll helper ----------------
function checkReady(h, events) {
  let rev = 0;
  if (h.kind === 'pipe') {
    if ((events & 1) && (h.totalBytes > 0 || h.writeRefs === 0)) rev |= 1;
    if ((events & 4) && h.readRefs > 0) rev |= 4;
  } else if (h.kind === 'tcp_conn') {
    if ((events & 1) && (h.rxBytes > 0 || h.eof || h.err !== 0)) rev |= 1;
    if ((events & 4) && !h.destroyed) rev |= 4;
  } else if (h.kind === 'tcp_listen') {
    if ((events & 1) && h.acceptQueue.length > 0) rev |= 1;
  } else if (h.kind === 'udp') {
    if ((events & 1) && h.rxQueue.length > 0) rev |= 1;
    if (events & 4) rev |= 4;
  }
  return rev;
}

function wakePollers(h, readyMask) {
  if (!h.pollWaiters || h.pollWaiters.length === 0) return;
  const keep = [];
  for (const w of h.pollWaiters) {
    const m = w.events & readyMask;
    if (m !== 0) {
      if (w.timer) clearTimeout(w.timer);
      w.reply({ revents: m });
    } else {
      keep.push(w);
    }
  }
  h.pollWaiters = keep;
}

// ---------------- TCP Conn handle ----------------
function wrapTcpSocket(sock) {
  const h = {
    id: nextHandleId++,
    kind: 'tcp_conn',
    refs: 1,
    sock,
    localIp: ipStrToU32(sock.localAddress),
    localPort: sock.localPort || 0,
    remoteIp: ipStrToU32(sock.remoteAddress),
    remotePort: sock.remotePort || 0,
    rxChunks: [],
    rxBytes: 0,
    eof: false,
    err: 0,
    destroyed: false,
    rxWaiters: [], // { maxLen, timer, reply }
    pollWaiters: [],
  };
  sock.on('data', (chunk) => {
    h.rxChunks.push(chunk);
    h.rxBytes += chunk.length;
    wakeTcpReaders(h);
  });
  sock.on('end', () => {
    h.eof = true;
    wakeTcpReaders(h);
  });
  sock.on('close', () => {
    h.eof = true;
    h.destroyed = true;
    wakeTcpReaders(h);
  });
  sock.on('error', (err) => {
    h.err = mapErrno(err, -104);
    h.eof = true;
    wakeTcpReaders(h);
  });
  return h;
}

function tcpDrain(h, maxLen) {
  const take = Math.min(maxLen, h.rxBytes);
  const out = Buffer.allocUnsafe(take);
  let off = 0;
  while (off < take) {
    const head = h.rxChunks[0];
    const need = take - off;
    if (head.length <= need) {
      head.copy(out, off);
      off += head.length;
      h.rxChunks.shift();
    } else {
      head.copy(out, off, 0, need);
      h.rxChunks[0] = head.subarray(need);
      off += need;
    }
  }
  h.rxBytes -= take;
  return out;
}

function wakeTcpReaders(h) {
  while (h.rxWaiters.length > 0 && (h.rxBytes > 0 || h.eof || h.err !== 0)) {
    const w = h.rxWaiters.shift();
    if (w.timer) clearTimeout(w.timer);
    if (h.rxBytes > 0) {
      w.reply({ bytes: tcpDrain(h, w.maxLen) });
    } else if (h.err !== 0 && !h.eof) {
      w.reply({ err: h.err });
    } else {
      w.reply({ bytes: Buffer.alloc(0) });
    }
  }
  if (h.rxBytes > 0 || h.eof || h.err !== 0) {
    wakePollers(h, 1);
  }
}

// ---------------- UDP handle ----------------
function ensureUdpSocket(h) {
  if (h.sock) return h.sock;
  const sock = dgram.createSocket({ type: 'udp4', reuseAddr: !!h.reuseAddr });
  h.sock = sock;
  sock.on('message', (msg, rinfo) => {
    h.rxQueue.push({
      data: Buffer.from(msg),
      ip: ipStrToU32(rinfo.address),
      port: rinfo.port,
    });
    wakeUdpReaders(h);
  });
  sock.on('error', () => {});
  return sock;
}

function wakeUdpReaders(h) {
  while (h.rxWaiters.length > 0 && h.rxQueue.length > 0) {
    const w = h.rxWaiters.shift();
    if (w.timer) clearTimeout(w.timer);
    const dg = h.rxQueue.shift();
    const slice = dg.data.length > w.maxLen ? dg.data.subarray(0, w.maxLen) : dg.data;
    w.reply({ bytes: slice, ip: dg.ip, port: dg.port });
  }
  if (h.rxQueue.length > 0) wakePollers(h, 1);
}

// ---------------- FD close & process cleanup ----------------
function closeFdEntry(entry) {
  const h = entry.handle;
  if (!h) return;
  if (h.kind === 'pipe') {
    if (entry.end === 'r') {
      h.readRefs = Math.max(0, h.readRefs - 1);
    } else {
      h.writeRefs = Math.max(0, h.writeRefs - 1);
      if (h.writeRefs === 0) wakePipeReaders(h);
    }
    return;
  }
  h.refs = Math.max(0, (h.refs || 1) - 1);
  if (h.refs > 0) return;
  if (h.kind === 'tcp_conn' && h.sock) {
    try { h.sock.end(); h.sock.destroy(); } catch {}
    h.destroyed = true;
    h.eof = true;
    wakeTcpReaders(h);
  } else if (h.kind === 'tcp_listen' && h.server) {
    try { h.server.close(); } catch {}
    for (const c of h.acceptQueue) {
      try { c.sock.destroy(); } catch {}
    }
    h.acceptQueue.length = 0;
    while (h.acceptWaiters.length > 0) {
      const w = h.acceptWaiters.shift();
      if (w.timer) clearTimeout(w.timer);
      w.reply({ err: -9 });
    }
  } else if (h.kind === 'udp' && h.sock) {
    try { h.sock.close(); } catch {}
    h.sock = null;
  }
}

function finishProc(proc, exitCode, sig) {
  if (proc.exited) return;
  proc.exited = true;
  proc.status = sig ? (sig & 0x7F) : ((exitCode & 0xFF) << 8);
  // Close all remaining broker fds owned by this process (sends EOF on pipes, etc.).
  for (const entry of proc.fds.values()) closeFdEntry(entry);
  proc.fds.clear();
  for (const p of proc.ports) {
    try { p.close(); } catch {}
  }
  proc.ports.clear();
  // Wake any parent waiting on this child.
  const parent = procs.get(proc.parentPid);
  if (parent) wakeWaiters(parent);
}

function wakeWaiters(parent) {
  if (parent.waiters.length === 0) return;
  const keep = [];
  for (const w of parent.waiters) {
    const res = tryReapChild(parent, w.targetPid);
    if (res !== null) {
      w.reply(res);
    } else {
      keep.push(w);
    }
  }
  parent.waiters = keep;
}

function tryReapChild(parent, targetPid) {
  let hasMatching = false;
  for (const cpid of parent.children) {
    const c = procs.get(cpid);
    if (!c || c.reaped) continue;
    if (targetPid !== -1 && targetPid !== cpid) continue;
    hasMatching = true;
    if (c.exited) {
      c.reaped = true;
      parent.children.delete(cpid);
      return { pid: BigInt(cpid), status: c.status };
    }
  }
  if (!hasMatching) return { pid: -10n, status: 0 }; // -ECHILD
  return null;
}

// ---------------- RPC handler ----------------
function attachClient(pid, port, ctrlSab) {
  const proc = procs.get(pid);
  if (!proc) return;
  proc.ports.add(port);
  const ctrl = new Int32Array(ctrlSab);
  const reply = makeReplier(port, ctrl);

  port.on('message', (msg) => {
    handleRpc(proc, msg, reply);
  });
}

function handleRpc(proc, msg, reply) {
  switch (msg.op) {
    case 'pipe_open': {
      const pipe = createPipeHandle();
      const rdFd = allocFd(proc, { handle: pipe, end: 'r', nonblock: false, rcvTimeoMs: 0, sndTimeoMs: 0 });
      const wrFd = allocFd(proc, { handle: pipe, end: 'w', nonblock: false, rcvTimeoMs: 0, sndTimeoMs: 0 });
      reply({ err: 0, rdFd, wrFd });
      return;
    }

    case 'fd_fcntl': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ res: -9 }); return; }
      if (msg.cmd === 3) { // F_GETFL
        reply({ res: entry.nonblock ? 0x800 : 0 });
      } else if (msg.cmd === 4) { // F_SETFL
        entry.nonblock = (msg.arg & 0x800) !== 0;
        reply({ res: 0 });
      } else {
        reply({ res: 0 });
      }
      return;
    }

    case 'fd_read': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      const h = entry.handle;
      if (h.kind === 'pipe') {
        if (entry.end !== 'r') { reply({ err: -9 }); return; }
        if (h.totalBytes > 0) {
          reply({ bytes: pipeDrain(h, msg.maxLen) });
        } else if (h.writeRefs === 0) {
          reply({ bytes: Buffer.alloc(0) });
        } else if (entry.nonblock) {
          reply({ err: -11 });
        } else {
          h.readWaiters.push({ maxLen: msg.maxLen, reply });
        }
        return;
      }
      if (h.kind === 'tcp_conn') {
        if (h.rxBytes > 0) {
          reply({ bytes: tcpDrain(h, msg.maxLen) });
        } else if (h.eof) {
          reply({ bytes: Buffer.alloc(0) });
        } else if (h.err !== 0) {
          reply({ err: h.err });
        } else if (entry.nonblock) {
          reply({ err: -11 });
        } else {
          const waiter = { maxLen: msg.maxLen, timer: null, reply };
          if (entry.rcvTimeoMs > 0) {
            waiter.timer = setTimeout(() => {
              const idx = h.rxWaiters.indexOf(waiter);
              if (idx >= 0) {
                h.rxWaiters.splice(idx, 1);
                reply({ err: -11 }); // -EAGAIN
              }
            }, entry.rcvTimeoMs);
          }
          h.rxWaiters.push(waiter);
        }
        return;
      }
      if (h.kind === 'udp') {
        if (h.rxQueue.length > 0) {
          const dg = h.rxQueue.shift();
          const slice = dg.data.length > msg.maxLen ? dg.data.subarray(0, msg.maxLen) : dg.data;
          reply({ bytes: slice, ip: dg.ip, port: dg.port });
        } else if (entry.nonblock) {
          reply({ err: -11 });
        } else {
          const waiter = { maxLen: msg.maxLen, timer: null, reply };
          if (entry.rcvTimeoMs > 0) {
            waiter.timer = setTimeout(() => {
              const idx = h.rxWaiters.indexOf(waiter);
              if (idx >= 0) {
                h.rxWaiters.splice(idx, 1);
                reply({ err: -11 });
              }
            }, entry.rcvTimeoMs);
          }
          h.rxWaiters.push(waiter);
        }
        return;
      }
      reply({ err: -9 });
      return;
    }

    case 'fd_write': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      const h = entry.handle;
      const data = Buffer.from(msg.data);
      if (h.kind === 'pipe') {
        if (entry.end !== 'w') { reply({ err: -9 }); return; }
        if (h.readRefs === 0) { reply({ err: -32 }); return; } // -EPIPE
        if (data.length > 0) {
          h.chunks.push(data);
          h.totalBytes += data.length;
          wakePipeReaders(h);
        }
        reply({ n: data.length });
        return;
      }
      if (h.kind === 'tcp_conn') {
        if (h.destroyed || !h.sock || h.sock.destroyed) { reply({ err: -32 }); return; }
        h.sock.write(data, (err) => {
          if (err) reply({ err: mapErrno(err, -32) });
          else reply({ n: data.length });
        });
        return;
      }
      reply({ err: -9 });
      return;
    }

    case 'fd_close': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      proc.fds.delete(msg.fd);
      closeFdEntry(entry);
      reply({ err: 0 });
      return;
    }

    case 'sock_open': {
      if (msg.domain !== 2 || (msg.type !== 1 && msg.type !== 2)) {
        reply({ err: -97 }); // -EAFNOSUPPORT
        return;
      }
      const handle = msg.type === 1
        ? { id: nextHandleId++, kind: 'tcp_init', refs: 1, reuseAddr: false, bindIp: 0, bindPort: 0, localIp: 0, localPort: 0 }
        : { id: nextHandleId++, kind: 'udp', refs: 1, reuseAddr: false, sock: null, localIp: 0, localPort: 0, rxQueue: [], rxWaiters: [], pollWaiters: [] };
      const fd = allocFd(proc, { handle, nonblock: false, rcvTimeoMs: 0, sndTimeoMs: 0 });
      reply({ fd });
      return;
    }

    case 'sock_setsockopt': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      if (msg.level === 1) {
        if (msg.opt === 2) entry.handle.reuseAddr = msg.val0 !== 0n;
        else if (msg.opt === 8) entry.handle.rcvBuf = Number(msg.val0);
        else if (msg.opt === 20) entry.rcvTimeoMs = Number(msg.val0) * 1000 + Math.floor(Number(msg.val1) / 1000);
        else if (msg.opt === 21) entry.sndTimeoMs = Number(msg.val0) * 1000 + Math.floor(Number(msg.val1) / 1000);
      }
      reply({ err: 0 });
      return;
    }

    case 'sock_bind': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      const h = entry.handle;
      if (h.kind === 'tcp_init') {
        h.bindIp = msg.ip >>> 0;
        h.bindPort = msg.port & 0xFFFF;
        h.localIp = h.bindIp;
        h.localPort = h.bindPort;
        reply({ err: 0 });
        return;
      }
      if (h.kind === 'udp') {
        const sock = ensureUdpSocket(h);
        const ipStr = ipU32ToStr(msg.ip);
        const onErr = (err) => {
          sock.off('listening', onListen);
          reply({ err: mapErrno(err, -98) });
        };
        const onListen = () => {
          sock.off('error', onErr);
          const addr = sock.address();
          h.localIp = ipStrToU32(addr.address);
          h.localPort = addr.port;
          if (h.rcvBuf) {
            try { sock.setRecvBufferSize(h.rcvBuf); } catch {}
          }
          reply({ err: 0 });
        };
        sock.once('error', onErr);
        sock.once('listening', onListen);
        sock.bind(msg.port & 0xFFFF, ipStr);
        return;
      }
      reply({ err: -22 });
      return;
    }

    case 'sock_listen': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      const h = entry.handle;
      if (h.kind !== 'tcp_init') { reply({ err: -22 }); return; }
      const acceptQueue = [];
      const acceptWaiters = [];
      const pollWaiters = [];
      const server = net.createServer((clientSock) => {
        const ch = wrapTcpSocket(clientSock);
        if (acceptWaiters.length > 0) {
          const w = acceptWaiters.shift();
          if (w.timer) clearTimeout(w.timer);
          const newFd = allocFd(w.proc, { handle: ch, nonblock: false, rcvTimeoMs: 0, sndTimeoMs: 0 });
          w.reply({ fd: newFd, ip: ch.remoteIp, port: ch.remotePort });
        } else {
          acceptQueue.push(ch);
          wakePollers(h, 1);
        }
      });
      h.kind = 'tcp_listen';
      h.server = server;
      h.acceptQueue = acceptQueue;
      h.acceptWaiters = acceptWaiters;
      h.pollWaiters = pollWaiters;
      const onErr = (err) => {
        server.off('listening', onListen);
        reply({ err: mapErrno(err, -98) });
      };
      const onListen = () => {
        server.off('error', onErr);
        const addr = server.address();
        h.localIp = ipStrToU32(addr.address);
        h.localPort = addr.port;
        reply({ err: 0 });
      };
      server.once('error', onErr);
      server.once('listening', onListen);
      server.listen({ host: ipU32ToStr(h.bindIp), port: h.bindPort, backlog: msg.backlog || 64 });
      return;
    }

    case 'sock_getsockname': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      const h = entry.handle;
      reply({ err: 0, ip: h.localIp >>> 0, port: h.localPort & 0xFFFF });
      return;
    }

    case 'sock_accept': {
      const entry = proc.fds.get(msg.fd);
      if (!entry || entry.handle.kind !== 'tcp_listen') { reply({ err: -22 }); return; }
      const h = entry.handle;
      if (h.acceptQueue.length > 0) {
        const ch = h.acceptQueue.shift();
        const newFd = allocFd(proc, { handle: ch, nonblock: false, rcvTimeoMs: 0, sndTimeoMs: 0 });
        reply({ fd: newFd, ip: ch.remoteIp, port: ch.remotePort });
        return;
      }
      if (entry.nonblock) { reply({ err: -11 }); return; }
      const waiter = { proc, timer: null, reply };
      if (entry.rcvTimeoMs > 0) {
        waiter.timer = setTimeout(() => {
          const idx = h.acceptWaiters.indexOf(waiter);
          if (idx >= 0) {
            h.acceptWaiters.splice(idx, 1);
            reply({ err: -11 });
          }
        }, entry.rcvTimeoMs);
      }
      h.acceptWaiters.push(waiter);
      return;
    }

    case 'sock_connect': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ err: -9 }); return; }
      const h = entry.handle;
      if (h.kind !== 'tcp_init') { reply({ err: -22 }); return; }
      const ipStr = ipU32ToStr(msg.ip);
      const port = msg.port & 0xFFFF;
      let done = false;
      const sock = net.createConnection({ host: ipStr, port });
      let timer = null;
      const finish = (errCode) => {
        if (done) return;
        done = true;
        if (timer) clearTimeout(timer);
        if (errCode !== 0) {
          try { sock.destroy(); } catch {}
          reply({ err: errCode });
        } else {
          const ch = wrapTcpSocket(sock);
          ch.refs = h.refs;
          entry.handle = ch;
          reply({ err: 0 });
        }
      };
      if (entry.sndTimeoMs > 0) {
        timer = setTimeout(() => finish(-110), entry.sndTimeoMs);
      }
      sock.once('connect', () => finish(0));
      sock.once('error', (err) => finish(mapErrno(err, -111)));
      return;
    }

    case 'sock_sendto': {
      const entry = proc.fds.get(msg.fd);
      if (!entry || entry.handle.kind !== 'udp') { reply({ err: -9 }); return; }
      const h = entry.handle;
      const sock = ensureUdpSocket(h);
      const buf = Buffer.from(msg.data);
      const ipStr = ipU32ToStr(msg.ip);
      sock.send(buf, msg.port & 0xFFFF, ipStr, (err) => {
        if (err) {
          reply({ err: mapErrno(err, -5) });
        } else {
          try {
            const addr = sock.address();
            h.localIp = ipStrToU32(addr.address);
            h.localPort = addr.port;
          } catch {}
          reply({ n: buf.length });
        }
      });
      return;
    }

    case 'sock_poll': {
      const entry = proc.fds.get(msg.fd);
      if (!entry) { reply({ revents: -9 }); return; }
      const h = entry.handle;
      const ready = checkReady(h, msg.events);
      if (ready !== 0 || msg.timeoutMs === 0) {
        reply({ revents: ready });
        return;
      }
      const waiter = { events: msg.events, timer: null, reply };
      if (msg.timeoutMs > 0 && msg.timeoutMs < 0x7FFFFFFF) {
        waiter.timer = setTimeout(() => {
          const idx = h.pollWaiters.indexOf(waiter);
          if (idx >= 0) {
            h.pollWaiters.splice(idx, 1);
            reply({ revents: 0 });
          }
        }, msg.timeoutMs);
      }
      h.pollWaiters.push(waiter);
      return;
    }

    case 'dns_resolve': {
      const lit = ipStrToU32(msg.host);
      if (lit !== 0) { reply({ err: 0, ip: lit }); return; }
      dns.lookup(msg.host, { family: 4 }, (err, addr) => {
        if (err || !addr) reply({ err: mapErrno(err, -2), ip: 0 });
        else reply({ err: 0, ip: ipStrToU32(addr) });
      });
      return;
    }

    case 'worker_fork': {
      const childPid = nextPid++;
      const child = createProc(childPid, proc.pid);
      proc.children.add(childPid);
      // Clone parent's broker fd table synchronously BEFORE returning childPid to parent.
      for (const [fdNum, entry] of proc.fds.entries()) {
        const h = entry.handle;
        if (h.kind === 'pipe') {
          if (entry.end === 'r') h.readRefs++;
          else h.writeRefs++;
        } else {
          h.refs = (h.refs || 1) + 1;
        }
        child.fds.set(fdNum, {
          handle: h,
          end: entry.end,
          nonblock: entry.nonblock,
          rcvTimeoMs: entry.rcvTimeoMs,
          sndTimeoMs: entry.sndTimeoMs,
        });
      }
      child.nextFd = proc.nextFd;

      const { port1: brokerEnd, port2: childEnd } = new MessageChannel();
      const childCtrlSab = new SharedArrayBuffer(16);
      attachClient(childPid, brokerEnd, childCtrlSab);

      const w = new Worker(WORKER_FORK_URL, {
        workerData: {
          wasmModule: msg.wasmModule,
          memSnapshot: msg.memSnapshot,
          shm: msg.shm,
          siteId: msg.siteId,
          pid: childPid,
          brokerPort: childEnd,
          brokerCtrlSab: childCtrlSab,
          argv: msg.argv,
          openDiskFds: msg.openDiskFds,
        },
        transferList: [childEnd, msg.memSnapshot.buffer],
      });
      child.worker = w;
      w.on('error', (err) => {
        process.stderr.write(`[wasm worker ${childPid} error] ${err.stack || err.message}\n`);
        finishProc(child, 1, 0);
      });
      w.on('exit', (code) => {
        finishProc(child, code || 0, 0);
      });
      reply({ pid: BigInt(childPid) });
      return;
    }

    case 'worker_exit': {
      finishProc(proc, msg.code || 0, 0);
      reply({ ok: true });
      return;
    }

    case 'worker_wait': {
      const targetPid = msg.targetPid === -1n || msg.targetPid === 0xFFFFFFFFFFFFFFFFn
        ? -1 : Number(msg.targetPid);
      const immediate = tryReapChild(proc, targetPid);
      if (immediate !== null) {
        reply(immediate);
        return;
      }
      if ((msg.options & 1) !== 0) { // WNOHANG
        reply({ pid: 0n, status: 0 });
        return;
      }
      proc.waiters.push({ targetPid, reply });
      return;
    }

    case 'worker_kill': {
      const target = procs.get(Number(msg.targetPid));
      if (!target) { reply({ err: -3 }); return; } // -ESRCH
      const sig = msg.sig || 9;
      if (target.worker && !target.exited) {
        finishProc(target, 0, sig);
        target.worker.terminate().catch(() => {});
      }
      reply({ err: 0 });
      return;
    }

    case 'shutdown': {
      for (const p of procs.values()) {
        if (p.pid !== 1 && p.worker && !p.exited) {
          p.worker.terminate().catch(() => {});
        }
        for (const entry of p.fds.values()) closeFdEntry(entry);
        p.fds.clear();
      }
      reply({ ok: true });
      setTimeout(() => process.exit(0), 5);
      return;
    }
  }
  reply({ err: -38 });
}

attachClient(1, workerData.port, workerData.ctrlSab);
