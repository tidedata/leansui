// Op 24 (DeepBook plan and quotes) against reality, read-only on Sui mainnet:
//
//   node tools/facts/deepbook.mjs [build/leanverify.wasm]
//
//   1. one snapshot of the three pools' objects (fetched over gRPC, full object BCS): op 24 and
//      WalrusOS's TypeScript (web/src/lib/v2/chain/deepbook.ts, fed the same bytes through a
//      TestOnly core) must give the same plan, quotes and hops, for the mint plan and for single
//      routes over a range of amounts;
//   2. op 24's quotes against DeepBook's own quote functions simulated on mainnet
//      (get_quantity_out_input_fee through walrusosTx.ts quoteSuiToWal / quoteSuiToWalViaUsdc);
//   3. op 24's plan against a simulation of the real mint PTB (the swaps themselves): the WAL the
//      Minted event deposits must equal op 24's walOut, and a floor one WAL lot above it must abort.
// Nothing is signed or sent.
import { loadLean, sdk, WEB, webModule, concat, u8, u32, u64, str, hex32, idList, objList, Reader, needIds, mainnetObjects } from './lib.mjs';

const wasm = process.argv[2] ?? 'build/leanverify.wasm';
const lean = await loadLean(wasm);
const sdkTx = await import(`${WEB}/../contracts/walrusos/sdk/walrusosTx.ts`);
const { DEEPBOOK_MAINNET: DB, buildMintPtb, quoteSuiToWal: serverDirect, quoteSuiToWalViaUsdc: serverVia, minOutWithSlippage } = sdkTx;
const ts = await webModule('src/lib/v2/chain/deepbook.ts');
const { deriveDynamicFieldID, normalizeSuiAddress, normalizeStructTag } = await sdk('utils');
const { Ed25519Keypair } = await sdk('keypairs/ed25519');

const DEPLOYER = '0x27cba495cbb84791511bc415b79c6f19509b07e9dcff4e7147c1a8eb381758e6';
const SUI = 1_000_000_000n;
const WAL_LOT = 100_000_000n;
let fails = 0;
let passes = 0;
const check = (ok, what) => {
  console.log(`${ok ? 'PASS' : 'FAIL'}  ${what}`);
  ok ? passes++ : fails++;
};
const info = (s) => console.log(`      ${s}`);
const j = (x) => JSON.stringify(x, (_k, v) => (typeof v === 'bigint' ? v.toString() : v));

let src = await mainnetObjects();

/** WalrusOS's TypeScript reads, served from the snapshot (a test double: TestOnly). */
function TestOnlySnapshotClient() {
  return {
    core: {
      __verifiedReads: true,
      async getObject({ objectId }) {
        const o = await src.get(objectId);
        if (!o || o.error) throw new Error(`object ${objectId}: ${o?.error ?? 'missing'}`);
        return { object: { objectId: o.objectId, type: o.type, content: o.content, version: o.version } };
      },
      async getDynamicField({ parentId, name }) {
        const id = deriveDynamicFieldID(parentId, name.type, name.bcs);
        const o = await src.get(id);
        if (!o || o.error) throw new Error(`field ${id}: ${o?.error ?? 'missing'}`);
        const m = /^0x0+2::dynamic_field::Field<u64,\s*(.*)>$/.exec(o.type);
        if (!m) throw new Error(`field ${id} has type ${o.type}`);
        return { dynamicField: { valueType: m[1], version: o.version, value: { bcs: o.content.slice(32 + name.bcs.length) } } };
      },
    },
  };
}

// ------------------------------------------------------------------ op 24

const leanTimes = [];
async function leanCall(mode, amount, maxIn, nowMs, bps = 100) {
  let ids = [];
  const unav = [];
  let rounds = 0;
  let ms = 0;
  for (;;) {
    rounds++;
    const objs = (await src.fetchMany(ids)).map((o, k) => ({ o, id: ids[k] }));
    for (const { o, id } of objs) if (o.error && !unav.includes(id)) unav.push(id);
    const req = concat(
      u8(mode), hex32(DB.originalPackageId), str(DB.walType), str(DB.usdcType),
      hex32(DB.poolWalSui), hex32(DB.poolSuiUsdc), hex32(DB.poolWalUsdc),
      u64(amount), u64(maxIn), u64(nowMs), u32(bps), idList(unav),
      objList(objs.filter(({ o }) => !o.error).map(({ o }) => o.objectBcs)),
    );
    const r = lean.facts(24, req);
    ms += r.ms;
    leanTimes.push({ mode, ms: r.ms, objects: objs.length, bytes: req.length });
    if (r.status === 4) {
      const more = needIds(r.out).filter((x) => !ids.includes(x));
      if (more.length === 0) throw new Error('op 24 asked again for objects it was given');
      ids = ids.concat(more);
      continue;
    }
    return { status: r.status, out: r.out, rounds, ms, objects: ids.length, lastMs: r.ms, reqBytes: req.length };
  }
}

function readHop(r) {
  return { poolId: r.id(), side: r.u8() ? 'buy-base' : 'sell-base', in: r.u64(), out: r.u64(), left: r.u64(), takerFee: r.u64(), lotSize: r.u64(), minSize: r.u64(), fills: r.u32(), slicesRead: r.u32(), innerVersion: String(r.u64()) };
}
function readRoute(r, route) {
  if (!r.u8()) return { route, error: r.str() };
  const q = { route, suiIn: r.u64(), walOut: r.u64(), suiLeft: r.u64(), usdcOut: r.u64(), usdcLeft: r.u64(), hops: [] };
  const n = r.u8();
  for (let i = 0; i < n; i++) q.hops.push(readHop(r));
  return q;
}
async function leanRoute(mode, a, now) {
  const l = await leanCall(mode, a, 0n, now);
  if (l.status !== 0) return { error: `status ${l.status}: ${new TextDecoder().decode(l.out)}` };
  return readRoute(new Reader(l.out), mode === 1 ? 'direct' : 'via-usdc');
}
async function leanPlan(a, maxIn, now, bps) {
  const l = await leanCall(0, a, maxIn, now, bps);
  if (l.status !== 0) return { error: `status ${l.status}: ${new TextDecoder().decode(l.out)}` };
  return readPlan(l.out);
}
function readPlan(out) {
  const r = new Reader(out);
  const k = r.u8();
  const p = { route: k === 0 ? 'direct' : 'via-usdc', suiIn: r.u64(), walOut: r.u64(), minWalOut: r.u64(), suiLeft: r.u64(), usdcLeft: r.u64() };
  p.direct = readRoute(r, 'direct');
  p.viaUsdc = readRoute(r, 'via-usdc');
  if (!r.done) throw new Error('trailing bytes in the plan');
  return p;
}

const hopKey = (h) => j({ poolId: normalizeSuiAddress(h.poolId), side: h.side, in: h.in, out: h.out, left: h.left, takerFee: h.takerFee, lotSize: h.lotSize, minSize: h.minSize, fills: h.fills, innerVersion: String(h.innerVersion) });
const routeKey = (q) => ('error' in q ? `error` : j({ suiIn: q.suiIn, walOut: q.walOut, suiLeft: q.suiLeft, usdcLeft: q.usdcLeft, hops: q.hops.map(hopKey) }));

// ------------------------------------------------------------------ 1. Lean = TypeScript on one snapshot

console.log('== 1. op 24 and WalrusOS TypeScript on the same mainnet bytes');
const nowMs = Date.now();
const SWAP = 3_500_000_000n;
const MAX_IN = 4_000_000_000n;
const tsPlan = await ts.planMintSwap(TestOnlySnapshotClient(), DB, SWAP, { nowMs, maxSuiIn: MAX_IN });
const lp = await leanCall(0, SWAP, MAX_IN, nowMs, 100);
check(lp.status === 0, `op 24 plan answered (status ${lp.status}) in ${lp.rounds} calls over ${lp.objects} objects, ${lp.ms.toFixed(2)} ms in Lean`);
const plan = readPlan(lp.out);
// FACTS_SNAPSHOT=file: this plan's request (every object it read) and what WalrusOS's TypeScript
// planned from the same bytes, for the offline test (tests/wasm/test_facts.mjs).
if (process.env.FACTS_SNAPSHOT) {
  const { writeFileSync } = await import('node:fs');
  const ids = [];
  let req;
  for (;;) {
    const objs = await src.fetchMany(ids);
    req = concat(u8(0), hex32(DB.originalPackageId), str(DB.walType), str(DB.usdcType), hex32(DB.poolWalSui), hex32(DB.poolSuiUsdc), hex32(DB.poolWalUsdc),
      u64(SWAP), u64(MAX_IN), u64(nowMs), u32(100), idList([]), objList(objs.map((o) => o.objectBcs)));
    const r = lean.facts(24, req);
    if (r.status !== 4) break;
    ids.push(...needIds(r.out).filter((x) => !ids.includes(x)));
  }
  const expect = { route: tsPlan.route, suiIn: tsPlan.suiIn, walOut: tsPlan.walOut, minWalOut: minOutWithSlippage(tsPlan.walOut, 100), suiLeft: tsPlan.suiLeft, usdcLeft: tsPlan.usdcLeft,
    direct: 'error' in tsPlan.direct ? null : tsPlan.direct.walOut, viaUsdc: 'error' in tsPlan.viaUsdc ? null : tsPlan.viaUsdc.walOut, nowMs, objects: ids.length };
  writeFileSync(process.env.FACTS_SNAPSHOT, JSON.stringify({ request: Buffer.from(req).toString('base64'), typescript: j(expect) }));
  info(`snapshot: ${req.length} bytes, ${ids.length} objects -> ${process.env.FACTS_SNAPSHOT}`);
}
check(plan.route === tsPlan.route && plan.suiIn === tsPlan.suiIn && plan.walOut === tsPlan.walOut && plan.suiLeft === tsPlan.suiLeft && plan.usdcLeft === tsPlan.usdcLeft,
  `plan: Lean ${plan.route} ${plan.suiIn} → ${plan.walOut} WAL units; TypeScript ${tsPlan.route} ${tsPlan.suiIn} → ${tsPlan.walOut}`);
check(routeKey(plan.direct) === routeKey(tsPlan.direct), `direct route identical (${'error' in plan.direct ? plan.direct.error : plan.direct.walOut})`);
check(routeKey(plan.viaUsdc) === routeKey(tsPlan.viaUsdc), `via-usdc route identical (${'error' in plan.viaUsdc ? plan.viaUsdc.error : plan.viaUsdc.walOut})`);
if (routeKey(plan.direct) !== routeKey(tsPlan.direct)) info(`lean ${routeKey(plan.direct)}\n      ts   ${routeKey(tsPlan.direct)}`);
if (routeKey(plan.viaUsdc) !== routeKey(tsPlan.viaUsdc)) info(`lean ${routeKey(plan.viaUsdc)}\n      ts   ${routeKey(tsPlan.viaUsdc)}`);
check(plan.minWalOut === minOutWithSlippage(plan.walOut, 100), `floor at 100 bps: ${plan.minWalOut} (TypeScript minOutWithSlippage: ${minOutWithSlippage(plan.walOut, 100)})`);
for (const bps of [0, 1, 50, 333, 10000]) {
  const x = readPlan((await leanCall(0, SWAP, MAX_IN, nowMs, bps)).out);
  check(x.minWalOut === minOutWithSlippage(x.walOut, bps) && x.minWalOut <= x.walOut, `floor at ${bps} bps: ${x.minWalOut} ≤ ${x.walOut}`);
}

const AMOUNTS = [100_000_000n, 500_000_000n, 1_000_000_000n, SWAP, 3_500_875_000n, 50n * SUI, 200n * SUI, 20_000n * SUI, 2_000_000n * SUI];
for (const a of AMOUNTS) {
  const t = await ts.quoteSuiToWalViaUsdc(TestOnlySnapshotClient(), DB, a, undefined, { nowMs });
  const l = await leanCall(2, a, 0n, nowMs);
  const q = l.status === 0 ? readRoute(new Reader(l.out), 'via-usdc') : { error: `status ${l.status}` };
  const same = !('error' in q) && q.walOut === t.walOut && q.suiLeft === t.suiLeft && q.usdcOut === t.usdcOut && q.usdcLeft === t.usdcLeft && hopKey(q.hops[0]) === hopKey(t.sell) && hopKey(q.hops[1]) === hopKey(t.buy);
  check(same, `via-usdc ${a} MIST: Lean ${j(q.walOut ?? q.error)} WAL, ${q.hops?.map((h) => h.fills).join('+')} fills; TypeScript ${t.walOut}`);
  if (!same) info(`lean ${j(q)}\n      ts   ${j(t)}`);
  let td;
  try {
    td = await ts.quoteSuiToWal(TestOnlySnapshotClient(), DB, a, undefined, { nowMs });
  } catch (e) {
    td = { error: e.message };
  }
  const ld = await leanCall(1, a, 0n, nowMs);
  const d = ld.status === 0 ? readRoute(new Reader(ld.out), 'direct') : { error: new TextDecoder().decode(ld.out) };
  const sameD = 'error' in td ? 'error' in d : !('error' in d) && d.walOut === td.walOut && d.suiLeft === td.suiLeft && d.hops[0].fills === td.fills;
  check(sameD, `direct ${a} MIST: Lean ${j(d.walOut ?? d.error)}; TypeScript ${j(td.walOut ?? td.error)}`);
}

// ------------------------------------------------------------------ 2. against DeepBook's own quote functions

console.log("== 2. op 24 against DeepBook's quote functions simulated on mainnet");
const plain = src.client;
for (const a of [500_000_000n, SWAP, 200n * SUI, 20_000n * SUI]) {
  for (let attempt = 1; attempt <= 5; attempt++) {
    src.clear();
    const now = Date.now();
    const l1 = await leanRoute(2, a, now);
    let s;
    try {
      s = await serverVia(plain, DB, a, DEPLOYER);
    } catch (e) {
      s = { error: e.message };
    }
    src.clear();
    const l2 = await leanRoute(2, a, Date.now());
    if ('error' in l1 || routeKey(l1) !== routeKey(l2)) {
      info(`via ${a}: the books moved during attempt ${attempt} (${l1.error ?? 'quotes differ'}); again`);
      continue;
    }
    if ('error' in s) {
      check(l1.usdcOut === 0n || l1.walOut === 0n, `via ${a} MIST: DeepBook's chained quote aborts (${s.error.slice(0, 60)}); Lean: usdcOut ${l1.usdcOut}, walOut ${l1.walOut}`);
    } else {
      check(l1.walOut === s.walOut && l1.suiLeft === s.suiLeft && l1.usdcOut === s.usdcOut && l1.usdcLeft === s.usdcLeft,
        `via ${a} MIST: Lean ${l1.walOut} WAL (sui left ${l1.suiLeft}, usdc ${l1.usdcOut}/${l1.usdcLeft}); DeepBook ${s.walOut} (${s.suiLeft}, ${s.usdcOut}/${s.usdcLeft})`);
    }
    break;
  }
}
for (let attempt = 1; attempt <= 5; attempt++) {
  src.clear();
  const l1 = await leanRoute(1, SWAP, Date.now());
  const s = await serverDirect(plain, DB, SWAP, DEPLOYER);
  src.clear();
  const l2 = await leanRoute(1, SWAP, Date.now());
  if ('error' in l1 || routeKey(l1) !== routeKey(l2)) { info(`direct: the books moved (${l1.error ?? 'quotes differ'}); again`); continue; }
  check(l1.walOut === s.walOut && l1.suiLeft === s.suiLeft, `direct ${SWAP} MIST: Lean ${l1.walOut} WAL, ${l1.suiLeft} left; DeepBook ${s.walOut}, ${s.suiLeft}`);
  break;
}

// ------------------------------------------------------------------ 3. the real swaps

console.log('== 3. op 24 against a simulation of the real mint PTB (the swaps themselves)');
const dep = await webModule('src/lib/v2/chain/config.ts');
const d = dep.walrusosDeployment('mainnet');
const cfg = dep.networkConfig('mainnet');
const wcfg = { packageId: d.packageId, registryId: d.registryId, walType: cfg.walType };
async function simulateMint(route, swapMist, minWalOut) {
  const { tx } = buildMintPtb({
    cfg: wcfg, sender: DEPLOYER, name: 'Route check',
    artSvg: `<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 8 8'><rect width='8' height='8' fill='gray'/></svg>`,
    sessionAddress: new Ed25519Keypair().toSuiAddress(), totalMist: 5n * SUI, swapMist, route, minWalOut, starterMist: 100_000_000n,
  });
  const r = await plain.core.simulateTransaction({ transaction: tx, include: { events: true, effects: true } });
  if (r.$kind !== 'Transaction') return { ok: false, status: j(r.FailedTransaction.status), wal: 0n };
  const minted = r.Transaction.events?.find((e) => e.eventType.endsWith('::vault::Minted'))?.json;
  return { ok: r.Transaction.status.success && !!minted, status: j(r.Transaction.status), wal: BigInt(minted?.wal_deposited ?? 0) };
}
for (const bps of [100]) {
  let done = false;
  for (let attempt = 1; attempt <= 6 && !done; attempt++) {
    src.clear();
    const p1 = await leanPlan(SWAP, MAX_IN, Date.now(), bps);
    if ('error' in p1) { info(`attempt ${attempt}: ${p1.error}`); continue; }
    const sim = await simulateMint(p1.route, p1.suiIn, p1.minWalOut);
    const high = await simulateMint(p1.route, p1.suiIn, p1.walOut + WAL_LOT);
    src.clear();
    const p2 = await leanPlan(SWAP, MAX_IN, Date.now(), bps);
    if ('error' in p2 || p1.walOut !== p2.walOut || p1.route !== p2.route) {
      info(`attempt ${attempt}: the books moved (${p1.walOut} → ${p2.walOut}); again`);
      continue;
    }
    done = true;
    check(sim.ok && sim.wal === p1.walOut, `mint PTB simulated on the plan's route (${p1.route}, ${p1.suiIn} MIST in, floor ${p1.minWalOut}): ${sim.wal} WAL units deposited, op 24 said ${p1.walOut}`);
    check(!high.ok && /12/.test(high.status), `a floor one WAL lot above the quote (${p1.walOut + WAL_LOT}) aborts: ${high.status.slice(0, 120)}`);
    // the other route too
    const other = p1.route === 'direct' ? p1.viaUsdc : p1.direct;
    if (!('error' in other) && other.walOut > 0n) {
      const so = await simulateMint(other.route, other.suiIn, minOutWithSlippage(other.walOut, 100));
      check(so.ok && so.wal === other.walOut, `mint PTB simulated on the other route (${other.route}, ${other.suiIn} in): ${so.wal} deposited, op 24 said ${other.walOut}`);
    }
  }
  if (!done) check(false, 'the books kept moving over 6 attempts');
}

const ms = leanTimes.map((t) => t.ms).sort((a, b) => a - b);
console.log(`op 24 calls: ${ms.length}; per call median ${ms[Math.floor(ms.length / 2)].toFixed(3)} ms, max ${ms[ms.length - 1].toFixed(3)} ms (node ${process.version}, ${wasm}, ${lean.size} bytes)`);
console.log(`${passes} passed, ${fails} failed`);
process.exit(fails ? 1 : 0);
