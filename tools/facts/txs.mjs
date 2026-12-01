// Ops 28-31 against WalrusOS's TypeScript on real mainnet data (read-only):
//
//   node --experimental-test-module-mocks tools/facts/txs.mjs [build/leanverify.wasm]
//
//   op 28  every function of every module of the packages WalrusOS calls       vs verify/movepkg.ts parseModule + moduleFunction
//          (walrusos, DeepBook, Walrus, 0x1, 0x2, 0x3)
//   op 29  effects of WalrusOS's own transactions (the deployer and the vault    vs verify/effects.ts decodeEffects, pickAnchor,
//          session) and of failed transactions from recent checkpoints             gasOf; chain/exec.ts createdObjects' filter
//   op 30  those transactions' bodies: the same body, re-picked gas, another     vs chain/exec.ts sameTransaction;
//          sender, another command; the built-body facts                          chain/resolve.ts buildVerified's gas reads
//   op 31  every owner kind on mainnet objects                                  vs verify/guard.ts ownerFromBcs
//
// Effects and transaction bytes come from Mysten's public GraphQL (effectsBcs, transactionBcs);
// packages from gRPC (full object BCS). Nothing is signed or sent.
import { mock } from 'node:test';
import { pathToFileURL } from 'node:url';
import path from 'node:path';
import { loadLean, sdk, WEB, webModule, concat, u8, u32, u64, str, hex32, toHex, obj0, Reader, mainnetObjects, td, te } from './lib.mjs';

const wasm = process.argv[2] ?? 'build/leanverify.wasm';
const lean = await loadLean(wasm);
const src = await mainnetObjects();
const plain = src.client;
const { normalizeSuiAddress: nsa, toBase58, fromBase58, fromBase64, toBase64 } = await sdk('utils');
const { bcs } = await sdk('bcs');

// chain/exec.ts reads the signed body through verifierFor(network).transactionData(digest): a
// TestOnly stand-in hands it the body under test.
let TestOnlySignedBody = null;
mock.module(pathToFileURL(path.join(WEB, 'src/lib/v2/verify/index.ts')).href, {
  exports: {
    verifierFor: () => ({ transactionData: async () => TestOnlySignedBody }),
    noteRefusal() {},
    noteUnchecked() {},
    verifiedObject: async () => {
      throw new Error('not in this test');
    },
  },
});
const movepkg = await webModule('src/lib/v2/verify/movepkg.ts');
const effectsTs = await webModule('src/lib/v2/verify/effects.ts');
const guardTs = await webModule('src/lib/v2/verify/guard.ts');
const execTs = await webModule('src/lib/v2/chain/exec.ts');
const config = await webModule('src/lib/v2/chain/config.ts');
const { TransactionDataBuilder } = await sdk('transactions');
const { DEEPBOOK_MAINNET: DB } = await import(`${WEB}/../contracts/walrusos/sdk/walrusosTx.ts`);

let fails = 0;
let passes = 0;
const check = (ok, what) => {
  console.log(`${ok ? 'PASS' : 'FAIL'}  ${what}`);
  ok ? passes++ : fails++;
};
const info = (s) => console.log(`      ${s}`);
const j = (x) => JSON.stringify(x, (_k, v) => (typeof v === 'bigint' ? v.toString() : v instanceof Uint8Array ? toHex(v) : v));
const times = {};
function call(op, input) {
  const r = lean.facts(op, input);
  (times[op] ??= []).push({ ms: r.ms, bytes: input.length });
  return r;
}
async function gql(query) {
  for (let attempt = 0; ; attempt++) {
    const r = await fetch('https://graphql.mainnet.sui.io/graphql', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ query }) });
    const b = await r.json().catch(() => ({ errors: [`HTTP ${r.status}`] }));
    if (!b.errors) return b.data;
    if (attempt >= 3) throw new Error(JSON.stringify(b.errors).slice(0, 300));
    await new Promise((res) => setTimeout(res, 1000 * (attempt + 1)));
  }
}

// ------------------------------------------------------------------ op 28

console.log('== op 28: Move function signatures from verified package bytes');
const ABIL = [[1, 'copy'], [2, 'drop'], [4, 'store'], [8, 'key']];
function readBody(r) {
  const t = r.u8();
  const prim = { 1: 'bool', 2: 'u8', 3: 'u16', 4: 'u32', 5: 'u64', 6: 'u128', 7: 'u256', 8: 'address' }[t];
  if (prim) return { $kind: prim };
  if (t === 9) return { $kind: 'vector', vector: readBody(r) };
  if (t === 10) {
    const typeName = r.str();
    const n = r.u32();
    return { $kind: 'datatype', datatype: { typeName, typeParameters: Array.from({ length: n }, () => readBody(r)) } };
  }
  if (t === 11) return { $kind: 'typeParameter', index: r.u32() };
  if (t === 12) return { $kind: 'unknown' };
  throw new Error(`body tag ${t}`);
}
const readSig = (r) => {
  const k = r.u8();
  return { reference: k === 1 ? 'immutable' : k === 2 ? 'mutable' : null, body: readBody(r) };
};
const deployment = config.walrusosDeployment('mainnet');
const stakingId = nsa(config.networkConfig('mainnet').walrus.packageConfig.stakingPoolId);
const [staking] = await src.fetchMany([stakingId]);
const walrusPkg = /^(0x[0-9a-f]{64})::/.exec(staking.type)[1];
const pkgs = [['walrusos', deployment.packageId], ['DeepBook', DB.packageId], ['Walrus', walrusPkg], ['0x1', '0x1'], ['0x2', '0x2'], ['0x3', '0x3']];
let fnTotal = 0;
for (const [label, id] of pkgs) {
  const [po] = await src.fetchMany([id]);
  if (po.error) {
    check(false, `op 28 ${label}: ${po.error}`);
    continue;
  }
  const mods = movepkg.packageModules(po.objectBcs);
  const want = [];
  for (const [name, bytes] of mods) {
    const m = movepkg.parseModule(bytes);
    for (const d of m.defs) {
      const h = m.functions[d.handle];
      if (h.module === m.self) want.push([name, m.identifiers[h.name], m]);
    }
  }
  // a few names that are not there: a module, and a function
  want.push(['no_such_module', 'f', null], [[...mods.keys()][0], 'no_such_function', null]);
  const req = concat(obj0(po.objectBcs), u32(want.length), ...want.flatMap(([m, f]) => [str(m), str(f)]));
  const r = call(28, req);
  if (r.status !== 0) {
    check(false, `op 28 ${label}: status ${r.status}: ${td.decode(r.out)}`);
    continue;
  }
  const rr = new Reader(r.out);
  const h = rr.head();
  const n = rr.u32();
  let same = 0;
  const bad = [];
  for (let k = 0; k < n; k++) {
    const st = rr.u8();
    const [mname, fname, m] = want[k];
    let ts;
    try {
      ts = m ? movepkg.moduleFunction(m, nsa(id), mname, fname) : null;
    } catch {
      ts = null;
    }
    if (st !== 0) {
      if (ts === null && (k >= want.length - 2)) same++;
      else bad.push(`${mname}::${fname} status ${st}`);
      continue;
    }
    const vis = ['private', 'public', 'friend'][rr.u8()];
    const isEntry = rr.u8() === 1;
    const ntp = rr.u32();
    const typeParameters = Array.from({ length: ntp }, () => {
      const a = rr.u8();
      return { isPhantom: false, constraints: ABIL.filter(([bit]) => a & bit).map(([, nm]) => nm) };
    });
    const parameters = Array.from({ length: rr.u32() }, () => readSig(rr));
    const returns = Array.from({ length: rr.u32() }, () => readSig(rr));
    const l = { packageId: nsa(id), moduleName: mname, name: fname, visibility: vis, isEntry, typeParameters, parameters, returns };
    if (ts && j(l) === j(ts)) same++;
    else bad.push(`${mname}::${fname}\n        lean ${j(l).slice(0, 300)}\n        ts   ${j(ts).slice(0, 300)}`);
  }
  fnTotal += n;
  check(rr.done && nsa(h.id) === nsa(id) && same === want.length,
    `op 28 ${label} ${nsa(id).slice(0, 10)}… v${h.version}: ${same}/${want.length} functions of ${mods.size} modules as moduleFunction (one call, ${req.length} bytes, ${times[28].at(-1).ms.toFixed(2)} ms)`);
  for (const b of bad.slice(0, 5)) info(b);
}
{
  // a package whose bytes are cut is refused; a Move object is not a package
  const [po] = await src.fetchMany(['0x2']);
  const cut = call(28, concat(obj0(po.objectBcs.subarray(0, po.objectBcs.length - 1)), u32(0)));
  check(cut.status === 2, `op 28 refuses a package cut by one byte: ${td.decode(cut.out).slice(0, 60)}`);
  const notPkg = call(28, concat(obj0(staking.objectBcs), u32(0)));
  check(notPkg.status === 2, `op 28 refuses a Move object: ${td.decode(notPkg.out).slice(0, 60)}`);
}

// ------------------------------------------------------------------ op 29

console.log('== op 29: transaction effects');
const DEPLOYER = '0x27cba495cbb84791511bc415b79c6f19509b07e9dcff4e7147c1a8eb381758e6';
const SESSION = '0xc9ab38bdaa249e22193e5e1c98c00518f2fdfe5f1c61c4df0cf26bbcf562a76d';
const txs = [];
for (const who of [DEPLOYER, SESSION]) {
  let after = null;
  for (let page = 0; page < 3; page++) {
    const d = await gql(`{ address(address: "${who}") { transactions(last: 50${after ? `, before: "${after}"` : ''}) { pageInfo { hasPreviousPage startCursor } nodes { digest transactionBcs effects { status effectsBcs } } } } }`);
    const t = d.address.transactions;
    txs.push(...t.nodes.map((x) => ({ ...x, from: who === DEPLOYER ? 'deployer' : 'session' })));
    if (!t.pageInfo.hasPreviousPage) break;
    after = t.pageInfo.startCursor;
  }
}
// failed transactions, from recent checkpoints
let failed = [];
{
  const top = (await gql(`{ checkpoint { sequenceNumber } }`)).checkpoint.sequenceNumber;
  for (let seq = top - 1; seq > top - 400 && failed.length < 25; seq--) {
    const d = await gql(`{ checkpoint(sequenceNumber: ${seq}) { transactions(first: 50) { nodes { digest transactionBcs effects { status effectsBcs } } } } }`);
    for (const n of d.checkpoint?.transactions?.nodes ?? []) if (n.effects?.status === 'FAILURE') failed.push({ ...n, from: `checkpoint ${seq}` });
  }
}
info(`${txs.length} WalrusOS transactions (deployer and vault session), ${failed.length} failed transactions from recent checkpoints`);

const ST_IN = ['DoesNotExist', 'Exists'];
const ST_OUT = ['DoesNotExist', 'ObjectWrite', 'PackageWrite', 'AccumulatorWriteV1'];
const ID_OP = ['None', 'Created', 'Deleted'];
function readOwner(r) {
  const k = r.u8();
  const a = r.id();
  const v = r.u64();
  if (k === 255) return null;
  if (k === 0) return { $kind: 'AddressOwner', AddressOwner: nsa(a) };
  if (k === 1) return { $kind: 'ObjectOwner', ObjectOwner: nsa(a) };
  if (k === 2) return { $kind: 'Shared', Shared: { initialSharedVersion: String(v) } };
  if (k === 3) return { $kind: 'Immutable', Immutable: true };
  if (k === 4) return { $kind: 'ConsensusAddressOwner', ConsensusAddressOwner: { startVersion: String(v), owner: nsa(a) } };
  return { $kind: 'Unknown' };
}
function readEffects(out) {
  const r = new Reader(out);
  const e = { version: r.u8(), success: r.u8() === 1 };
  const variant = r.u32();
  const hasCmd = r.u8();
  const cmd = r.u64();
  e.error = { variant, command: hasCmd ? Number(cmd) : null, message: r.str() };
  e.checkpoint = r.u64();
  e.level = r.u8();
  if (e.level >= 1) {
    e.epoch = r.u64();
    e.gas = { computation: r.u64(), storage: r.u64(), rebate: r.u64(), nonRefundable: r.u64() };
    const neg = r.u8();
    const mag = r.u64();
    e.gas.total = neg ? -mag : mag;
    e.txDigest = toBase58(r.bytes(32));
  }
  if (e.level >= 2) {
    e.lamport = r.u64();
    const n = r.u32();
    e.changes = [];
    for (let i = 0; i < n; i++) {
      const objectId = nsa(r.id());
      const inExists = r.u8();
      const inVersion = r.u64();
      const inDigest = r.bytes(32);
      const inOwner = readOwner(r);
      const outState = r.u8();
      const outVersion = r.u64();
      const outDigest = r.bytes(32);
      const outOwner = readOwner(r);
      const idOp = r.u8();
      e.changes.push({
        objectId, inputState: ST_IN[inExists], inputVersion: inExists ? String(inVersion) : null, inputDigest: inExists ? toBase58(inDigest) : null,
        inputOwner: inExists ? inOwner : null, outputState: ST_OUT[outState], outputVersion: outState === 1 || outState === 2 ? String(outVersion) : null,
        outputDigest: outState === 1 || outState === 2 ? toBase58(outDigest) : null, outputOwner: outState === 1 ? outOwner : null, idOperation: ID_OP[idOp],
      });
    }
    const gi = r.u32();
    const ai = r.u32();
    e.gasIndex = gi === 0xffffffff ? null : gi;
    e.anchorIndex = ai === 0xffffffff ? null : ai;
    e.created = Array.from({ length: r.u32() }, () => r.u32());
  }
  if (!r.done) throw new Error('trailing bytes in op 29 output');
  return e;
}
const normOwner = (o) => (o == null ? null : o.$kind === 'AddressOwner' ? { $kind: 'AddressOwner', AddressOwner: nsa(o.AddressOwner) } : o.$kind === 'ObjectOwner' ? { $kind: 'ObjectOwner', ObjectOwner: nsa(o.ObjectOwner) } : o.$kind === 'ConsensusAddressOwner' ? { $kind: 'ConsensusAddressOwner', ConsensusAddressOwner: { startVersion: String(o.ConsensusAddressOwner.startVersion), owner: nsa(o.ConsensusAddressOwner.owner) } } : o.$kind === 'Shared' ? { $kind: 'Shared', Shared: { initialSharedVersion: String(o.Shared.initialSharedVersion) } } : o);
let effSame = 0;
let effCount = 0;
const effBad = [];
let levels = { 0: 0, 1: 0, 2: 0 };
let withAbort = 0;
for (const t of [...txs, ...failed]) {
  if (!t.effects?.effectsBcs) continue;
  effCount++;
  const eb = fromBase64(t.effects.effectsBcs);
  const r = call(29, concat(u8(0), u32(eb.length), eb));
  if (r.status !== 0) {
    effBad.push(`${t.digest}: status ${r.status} ${td.decode(r.out)}`);
    continue;
  }
  const l = readEffects(r.out);
  levels[l.level]++;
  const d = effectsTs.decodeEffects(eb);
  const problems = [];
  if (l.success !== d.success) problems.push('success');
  if (!d.success) {
    if (l.error.message !== d.error) problems.push(`message lean "${l.error.message}" ts "${d.error}"`);
    if (l.error.variant === 12) withAbort++;
  }
  if (d.effects) {
    const e = d.effects;
    const g = effectsTs.gasOf(e);
    if (l.level < 1 || l.gas.total !== g.total || l.gas.computation !== g.computation || l.gas.storage !== g.storage || l.gas.rebate !== g.rebate || String(l.gas.nonRefundable) !== String(e.gasUsed.nonRefundableStorageFee)) problems.push('gas');
    if (l.level >= 1 && l.txDigest !== e.transactionDigest) problems.push('tx digest');
    if (l.level >= 1 && l.txDigest !== t.digest) problems.push('tx digest vs the queried digest');
    if (e.version === 2) {
      if (l.level !== 2) problems.push(`level ${l.level}`);
      else {
        const tsCh = e.changedObjects.map((c) => ({ objectId: nsa(c.objectId), inputState: c.inputState, inputVersion: c.inputVersion == null ? null : String(c.inputVersion), inputDigest: c.inputDigest ?? null, inputOwner: normOwner(c.inputOwner), outputState: c.outputState, outputVersion: c.outputVersion == null ? null : String(c.outputVersion), outputDigest: c.outputDigest ?? null, outputOwner: normOwner(c.outputOwner), idOperation: c.idOperation }));
        if (j(tsCh) !== j(l.changes)) {
          problems.push('changed objects');
          for (let k = 0; k < tsCh.length; k++) if (j(tsCh[k]) !== j(l.changes[k])) { problems.push(`  lean ${j(l.changes[k])}\n        ts   ${j(tsCh[k])}`); break; }
        }
        if (String(l.lamport) !== String(e.lamportVersion)) problems.push('lamport');
        const a = effectsTs.pickAnchor(e);
        const la = l.anchorIndex == null ? null : { objectId: l.changes[l.anchorIndex].objectId, version: l.changes[l.anchorIndex].outputVersion };
        if (j(a) !== j(la)) problems.push(`anchor lean ${j(la)} ts ${j(a)}`);
        const gasTs = e.gasObject ? nsa(e.gasObject.objectId) : null;
        const gasL = l.gasIndex == null ? null : l.changes[l.gasIndex].objectId;
        if (gasTs !== gasL) problems.push(`gas object lean ${gasL} ts ${gasTs}`);
        const madeTs = e.changedObjects.filter((x) => x.idOperation === 'Created' && x.outputState === 'ObjectWrite' && x.outputVersion && x.outputDigest).map((x) => nsa(x.objectId));
        if (j(madeTs) !== j(l.created.map((k) => l.changes[k].objectId))) problems.push('created');
      }
    }
  } else if (l.level !== 0) problems.push('the SDK could not read past the status; Lean did');
  if (problems.length === 0) effSame++;
  else effBad.push(`${t.digest} (${t.from}): ${problems.join('; ')}`);
}
check(effSame === effCount && effCount > 0,
  `op 29: ${effSame}/${effCount} effects (${levels[2]} V2 with changes, ${levels[1]} V1, ${levels[0]} status only; ${failed.length} failed, ${withAbort} MoveAbort) give the same status, message, gas, changed objects, anchor, gas object and created list as decodeEffects / gasOf / pickAnchor`);
for (const b of effBad.slice(0, 6)) info(b);
{
  const t = txs.find((x) => x.effects?.effectsBcs);
  const eb = fromBase64(t.effects.effectsBcs);
  const cut = call(29, concat(u8(0), u32(eb.length - 1), eb.subarray(0, eb.length - 1)));
  const lc = cut.status === 0 ? readEffects(cut.out) : null;
  check(cut.status !== 0 || lc.level === 0, `op 29 on effects cut by one byte: ${cut.status === 0 ? `status only (level ${lc.level})` : `refused: ${td.decode(cut.out).slice(0, 60)}`}`);
}

// ------------------------------------------------------------------ op 30

console.log('== op 30: transaction bodies');
let sameOk = 0;
let sameN = 0;
const bodyBad = [];
for (const t of txs.slice(0, 40)) {
  if (!t.transactionBcs) continue;
  const body = fromBase64(t.transactionBcs);
  let parsed;
  try {
    parsed = bcs.TransactionData.parse(body);
  } catch {
    continue;
  }
  if (!parsed.V1 || parsed.V1.kind.$kind !== 'ProgrammableTransaction') continue;
  const digest = fromBase58(t.digest);
  // variants: the same body; gas re-picked (price + 1, budget − 1); another sender; one command fewer or an input changed
  const v = parsed.V1;
  const regas = bcs.TransactionData.serialize({ V1: { ...v, gasData: { ...v.gasData, price: String(BigInt(v.gasData.price) + 1n), budget: String(BigInt(v.gasData.budget) - 1n) } } }).toBytes();
  const resend = bcs.TransactionData.serialize({ V1: { ...v, sender: '0x' + '11'.repeat(32) } }).toBytes();
  const pt = v.kind.ProgrammableTransaction;
  const rekind = pt.commands.length > 1
    ? bcs.TransactionData.serialize({ V1: { ...v, kind: { ProgrammableTransaction: { ...pt, commands: pt.commands.slice(0, -1) } } } }).toBytes()
    : bcs.TransactionData.serialize({ V1: { ...v, kind: { ProgrammableTransaction: { inputs: [...pt.inputs, { Pure: { bytes: toBase64(new Uint8Array([1])) } }], commands: pt.commands } } } }).toBytes();
  for (const [what, built] of [['same body', body], ['gas re-picked', regas], ['another sender', resend], ['another programmable transaction', rekind]]) {
    sameN++;
    const r = call(30, concat(u8(0), digest, u32(body.length), body, u32(built.length), built));
    if (r.status !== 0) {
      bodyBad.push(`${t.digest} ${what}: status ${r.status} ${td.decode(r.out)}`);
      continue;
    }
    const rr = new Reader(r.out);
    const same = rr.u8() === 1;
    const reason = rr.str();
    TestOnlySignedBody = body;
    let tsSame = true;
    try {
      await execTs.sameTransaction('mainnet', t.digest, built);
    } catch {
      tsSame = false;
    }
    if (same === tsSame && (same ? reason === '' : reason !== '')) sameOk++;
    else bodyBad.push(`${t.digest} ${what}: lean ${same} (${reason}), ts ${tsSame}`);
  }
  // mode 1: the built body's facts, as buildVerified reads them
  const d = TransactionDataBuilder.fromBytes(body);
  const r1 = call(30, concat(u8(1), u64(BigInt(d.gasData.price)), u64(5_000_000_000n), u32(body.length), body));
  const rr = new Reader(r1.out);
  const ld = toBase58(rr.bytes(32));
  const sender = nsa(rr.id());
  const gasOwner = nsa(rr.id());
  const price = rr.u64();
  const budget = rr.u64();
  const payments = rr.u32();
  const priceOk = rr.u8();
  const budgetOk = rr.u8();
  const senderOk = rr.u8();
  sameN++;
  if (r1.status === 0 && rr.done && ld === TransactionDataBuilder.getDigestFromBytes(body) && ld === t.digest && sender === nsa(d.sender) && gasOwner === nsa(d.gasData.owner) && price === BigInt(d.gasData.price) && budget === BigInt(d.gasData.budget) && payments === d.gasData.payment.length && priceOk === 1 && budgetOk === (budget <= 5_000_000_000n ? 1 : 0) && senderOk === 1) sameOk++;
  else bodyBad.push(`${t.digest} mode 1 differs`);
}
check(sameOk === sameN && sameN > 0, `op 30: ${sameOk}/${sameN} checks (same body, gas re-picked, another sender, another command, and the built-body facts) as sameTransaction / TransactionDataBuilder`);
for (const b of bodyBad.slice(0, 5)) info(b);
{
  const t = txs.find((x) => x.transactionBcs);
  const body = fromBase64(t.transactionBcs);
  const wrong = new Uint8Array(32);
  const r = call(30, concat(u8(0), wrong, u32(body.length), body, u32(body.length), body));
  check(r.status === 2, `op 30 refuses a body that does not hash to the digest: ${td.decode(r.out)}`);
}

// ------------------------------------------------------------------ op 31

console.log('== op 31: owners');
const ownerCases = [
  { AddressOwner: DEPLOYER },
  { ObjectOwner: SESSION },
  { Shared: { initialSharedVersion: '1115933382' } },
  { Immutable: true },
  { ConsensusAddressOwner: { startVersion: '42', owner: DEPLOYER } },
];
// and the owners of real objects of each kind
const objs = await src.fetchMany([stakingId, '0x2', '0x6', deployment.packageId]);
let ownSame = 0;
for (const oc of ownerCases) {
  const ob = bcs.Owner.serialize(oc).toBytes();
  const r = call(31, concat(u32(ob.length), ob));
  const lo = r.status === 0 ? readOwner(new Reader(r.out)) : null;
  const to = guardTs.ownerFromBcs(ob);
  if (j(normOwner(lo)) === j(normOwner(to))) ownSame++;
  else info(`lean ${j(lo)} ts ${j(to)}`);
}
check(ownSame === ownerCases.length, `op 31: ${ownSame}/${ownerCases.length} owner kinds as ownerFromBcs (owners of ${objs.filter((o) => !o.error).length} real objects included in the kinds: ${[...new Set(objs.map((o) => o.owner?.$kind))].join(', ')})`);
{
  const r = call(31, concat(u32(2), new Uint8Array([3, 0])));
  check(r.status === 2, `op 31 refuses bytes after an Owner: ${td.decode(r.out)}`);
}

for (const [op, ts] of Object.entries(times)) {
  const ms = ts.map((t) => t.ms).sort((a, b) => a - b);
  console.log(`op ${op}: ${ms.length} calls, median ${ms[Math.floor(ms.length / 2)].toFixed(3)} ms, max ${ms.at(-1).toFixed(3)} ms, largest input ${Math.max(...ts.map((t) => t.bytes))} bytes`);
}
console.log(`${passes} passed, ${fails} failed`);
process.exit(fails ? 1 : 0);
