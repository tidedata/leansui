#!/usr/bin/env node
// Times each facts op (docs/FACTS.md) on recorded mainnet requests, in node and in Chrome:
//
//   FACTS_RECORD=/tmp/req node tools/facts/deepbook.mjs ...   (and objects.mjs, txs.mjs): record
//   node tools/facts/bench.mjs /tmp/req build/leanverify.wasm [build/leanverify-simd.wasm ...]
//
// Each request is a real call that answered (op<N>-median.bin: the one at the median time of its
// conformance run, op<N>-max.bin: the largest). A sample runs the call back to back for at least
// 20 ms and divides; the figure is the median of 9 samples, after 3 warm-up calls. Chrome is
// Chrome for Testing (CHROME_PATH, never /Applications/Google Chrome.app), headless, with its own
// profile under /tmp (deleted afterwards), on a page served cross-origin isolated (5 µs timers).
import fs from 'node:fs';
import http from 'node:http';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';

const [dir, ...wasms] = process.argv.slice(2);
if (!dir || wasms.length === 0) {
  console.error('usage: node tools/facts/bench.mjs <request dir> <leanverify.wasm> [more.wasm ...]');
  process.exit(2);
}
const reqs = fs.readdirSync(dir).filter((f) => /^op\d+-(median|max)\.bin$/.test(f)).sort((a, b) => parseInt(a.slice(2)) - parseInt(b.slice(2)) || a.localeCompare(b));

// The same timing code runs in node and in the page.
const timingSource = String.raw`
function instance(bytes) {
  let memory;
  const ex = new WebAssembly.Instance(new WebAssembly.Module(bytes), {
    env: {
      write_stdout: (p, l) => l, write_stderr: (p, l) => l, clock_ms: () => BigInt(Date.now()),
      random_bytes: (p, l) => { crypto.getRandomValues(new Uint8Array(memory.buffer, p, l)); return l; },
      exit: (c) => { throw new Error('exit(' + c + ')'); },
    },
  }).exports;
  memory = ex.memory;
  return (op, input) => {
    const ptr = ex.alloc(input.length) >>> 0;
    new Uint8Array(memory.buffer).set(input, ptr);
    const status = ex.facts(op, ptr, input.length) >>> 0;
    ex.free(ptr, input.length);
    ex.clear_output();
    return status;
  };
}
function timeOne(call, op, input) {
  for (let i = 0; i < 3; i++) if (call(op, input) !== 0) throw new Error('op ' + op + ': status ' + call(op, input));
  const samples = [];
  for (let s = 0; s < 9; s++) {
    let k = 0;
    const t0 = performance.now();
    let t = t0;
    while (t - t0 < 20) { call(op, input); k++; t = performance.now(); }
    samples.push((t - t0) / k);
  }
  samples.sort((a, b) => a - b);
  return { median: samples[4], best: samples[0] };
}
function runAll(wasmList, reqList) {
  const out = [];
  for (const w of wasmList) {
    const call = instance(w.bytes);
    for (const r of reqList) {
      const op = parseInt(r.name.slice(2));
      out.push({ wasm: w.name, req: r.name, bytes: r.bytes.length, ...timeOne(call, op, r.bytes) });
    }
  }
  return out;
}`;
const runAll = new Function(`${timingSource}; return runAll;`)();

const wasmList = wasms.map((p) => ({ name: path.basename(p), bytes: new Uint8Array(fs.readFileSync(p)) }));
const reqList = reqs.map((f) => ({ name: f.replace('.bin', ''), bytes: new Uint8Array(fs.readFileSync(path.join(dir, f))) }));

const nodeRes = runAll(wasmList, reqList);

// ------------------------------------------------------------------ Chrome
const CHROME = process.env.CHROME_PATH ?? '';
if (/\/Applications\/Google Chrome\.app\//.test(CHROME)) throw new Error('refusing to start the system Chrome: use Chrome for Testing');
let chromeRes = null;
let chromeVersion = '';
if (fs.existsSync(CHROME) && process.env.NO_CHROME !== '1') {
  const page = `<!doctype html><meta charset=utf-8><title>facts bench</title><script type=module>
${timingSource}
const list = await (await fetch('/list')).json();
const get = async (u) => new Uint8Array(await (await fetch(u)).arrayBuffer());
const ws = []; for (const w of list.wasms) ws.push({ name: w, bytes: await get('/wasm/' + w) });
const rs = []; for (const r of list.reqs) rs.push({ name: r, bytes: await get('/req/' + r) });
let body;
try { body = JSON.stringify({ isolated: crossOriginIsolated, ua: navigator.userAgent, results: runAll(ws, rs) }); }
catch (e) { body = JSON.stringify({ error: String(e) }); }
await fetch('/result', { method: 'POST', body });
</script>`;
  const headers = { 'Cross-Origin-Opener-Policy': 'same-origin', 'Cross-Origin-Embedder-Policy': 'require-corp' };
  let done;
  const result = new Promise((res) => (done = res));
  const server = http.createServer((req, res) => {
    const u = req.url;
    if (u === '/') { res.writeHead(200, { ...headers, 'content-type': 'text/html' }); return res.end(page); }
    if (u === '/list') { res.writeHead(200, { ...headers, 'content-type': 'application/json' }); return res.end(JSON.stringify({ wasms: wasmList.map((w) => w.name), reqs: reqList.map((r) => r.name) })); }
    if (u.startsWith('/wasm/')) { const w = wasmList.find((x) => x.name === u.slice(6)); res.writeHead(200, { ...headers, 'content-type': 'application/wasm' }); return res.end(w.bytes); }
    if (u.startsWith('/req/')) { const r = reqList.find((x) => x.name === u.slice(5)); res.writeHead(200, { ...headers, 'content-type': 'application/octet-stream' }); return res.end(r.bytes); }
    if (u === '/result' && req.method === 'POST') {
      let b = '';
      req.on('data', (c) => (b += c));
      req.on('end', () => { res.writeHead(204, headers); res.end(); done(JSON.parse(b)); });
      return;
    }
    res.writeHead(404); res.end();
  });
  await new Promise((r) => server.listen(0, '127.0.0.1', r));
  const port = server.address().port;
  const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'facts-bench-chrome-'));
  const chrome = spawn(CHROME, ['--headless=new', `--user-data-dir=${profile}`, '--no-first-run', '--no-default-browser-check', '--disable-extensions',
    '--disable-background-networking', '--disable-component-update', `http://127.0.0.1:${port}/`], { stdio: ['ignore', 'ignore', 'pipe'] });
  chrome.stderr.on('data', () => {});
  const timeout = setTimeout(() => done({ error: 'Chrome did not answer in 300 s' }), 300_000);
  const r = await result;
  clearTimeout(timeout);
  chrome.kill('SIGTERM');
  await new Promise((res) => chrome.once('exit', res));
  server.close();
  fs.rmSync(profile, { recursive: true, force: true });
  if (r.error) console.error(`Chrome: ${r.error}`);
  else {
    chromeRes = r.results;
    chromeVersion = `${/Chrome\/[\d.]+/.exec(r.ua)?.[0] ?? r.ua}${r.isolated ? ', cross-origin isolated' : ''}`;
  }
}

// ------------------------------------------------------------------ report
const fmt = (x) => (x < 0.01 ? `${(x * 1000).toFixed(2)} µs` : x < 1 ? `${(x * 1000).toFixed(1)} µs` : `${x.toFixed(2)} ms`);
console.log(`node ${process.version}${chromeRes ? `; ${chromeVersion}` : '; Chrome not run'}; ${os.cpus()[0].model}`);
console.log(['module', 'request', 'bytes', 'node median', 'node best', 'Chrome median', 'Chrome best'].join('\t'));
for (const a of nodeRes) {
  const c = chromeRes?.find((x) => x.wasm === a.wasm && x.req === a.req);
  console.log([a.wasm, a.req, a.bytes, fmt(a.median), fmt(a.best), c ? fmt(c.median) : '-', c ? fmt(c.best) : '-'].join('\t'));
}
if (process.env.FACTS_BENCH_JSON) fs.writeFileSync(process.env.FACTS_BENCH_JSON, JSON.stringify({ node: nodeRes, chrome: chromeRes, chromeVersion }, null, 1));
