// Ops 20-23 and 25-27 against WalrusOS's TypeScript on real mainnet objects (read-only):
//
//   node --experimental-test-module-mocks tools/facts/objects.mjs [build/leanverify.wasm]
//
//   op 20  every walrusos Computer on mainnet (found by type over GraphQL)     vs chain/vault.ts decodeComputer / listComputers
//   op 21  their Vaults                                                         vs chain/vault.ts readVault
//   op 22  each vault's balances, allowances and custody blobs                  vs readBalances / readAllowances / readCustodyBlobs
//   op 23  SUI coins of the deployer and the vault sessions                     vs suiBalance's coin sum (listCoins)
//   op 25  address balances (owners with and without one)                       vs chain/resolve.ts addressBalance
//   op 26  the 141 model SharedBlobs in models/walrus-models.json               vs ai/sharedBlob.ts splitSharedBlob + its checks
//   op 27  the Sui system state (0x5 and its inner field)                       vs verify/sysstate.ts decodeSystemState
//
// The TypeScript reads go to the same mainnet node through a TestOnly stand-in for
// chain/client.ts's suiClient (the plain gRPC client): what is compared is what each side decides
// from the bytes. Every object op 2x is handed is the full object BCS read over gRPC.
import { mock } from 'node:test';
import { pathToFileURL } from 'node:url';
import path from 'node:path';
import { readFileSync } from 'node:fs';
import { loadLean, sdk, WEB, webModule, concat, u8, u32, u64, str, hex32, toHex, objList, obj0, Reader, needIds, mainnetObjects, td } from './lib.mjs';

const wasm = process.argv[2] ?? 'build/leanverify.wasm';
const lean = await loadLean(wasm);
const src = await mainnetObjects();
const plain = src.client;
const TestOnlyPlainClient = () => plain;
mock.module(pathToFileURL(path.join(WEB, 'src/lib/v2/chain/client.ts')).href, {
  exports: {
    suiClient: TestOnlyPlainClient,
    pinnedClient: TestOnlyPlainClient,
    getNetwork: () => 'mainnet',
    setNetwork() {},
    setTideKey() {},
    hasTideKey: () => false,
    failoverStats: () => ({}),
  },
});
const vaultTs = await webModule('src/lib/v2/chain/vault.ts');
const resolveTs = await webModule('src/lib/v2/chain/resolve.ts');
const sharedTs = await webModule('src/lib/v2/ai/sharedBlob.ts');
const sysTs = await webModule('src/lib/v2/verify/sysstate.ts');
const config = await webModule('src/lib/v2/chain/config.ts');
const { normalizeSuiAddress: nsa, normalizeStructTag, deriveDynamicFieldID } = await sdk('utils');
const { bcs, TypeTagSerializer } = await sdk('bcs');

const dep = config.walrusosDeployment('mainnet');
const PKG = nsa(dep.packageId);
const DEPLOYER = '0x27cba495cbb84791511bc415b79c6f19509b07e9dcff4e7147c1a8eb381758e6';
const SUI = normalizeStructTag('0x2::sui::SUI');
const WAL = normalizeStructTag(config.networkConfig('mainnet').walType);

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
const okOut = (r, what) => {
  if (r.status !== 0) throw new Error(`${what}: status ${r.status}: ${td.decode(r.out)}`);
  return new Reader(r.out);
};
async function bcsOf(ids) {
  const os = await src.fetchMany(ids);
  for (const [k, o] of os.entries()) if (o.error) throw new Error(`object ${ids[k]}: ${o.error}`);
  return os;
}
const ownerAddr = (o) => (o.owner?.$kind === 'AddressOwner' ? nsa(o.owner.AddressOwner) : o.owner?.$kind === 'ObjectOwner' ? nsa(o.owner.ObjectOwner) : null);
const OWNER_KIND = { AddressOwner: 0, ObjectOwner: 1, Shared: 2, Immutable: 3, ConsensusAddressOwner: 4 };
function headMatches(h, o) {
  return nsa(h.id) === nsa(o.objectId) && String(h.version) === String(o.version) && h.ownerKind === OWNER_KIND[o.owner.$kind] && (ownerAddr(o) === null || nsa(h.ownerAddr) === ownerAddr(o)) && h.checkedHere === 0;
}

async function gql(query) {
  const r = await fetch('https://graphql.mainnet.sui.io/graphql', { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ query }) });
  const b = await r.json();
  if (b.errors) throw new Error(JSON.stringify(b.errors));
  return b.data;
}
async function allOfType(type) {
  const out = [];
  let after = null;
  for (;;) {
    const d = await gql(`{ objects(filter: {type: "${type}"}, first: 50${after ? `, after: "${after}"` : ''}) { pageInfo { hasNextPage endCursor } nodes { address } } }`);
    out.push(...d.objects.nodes.map((n) => n.address));
    if (!d.objects.pageInfo.hasNextPage) return out;
    after = d.objects.pageInfo.endCursor;
  }
}
async function fieldIds(parentId) {
  const ids = [];
  let cursor = null;
  do {
    const p = await plain.core.listDynamicFields({ parentId, cursor });
    ids.push(...p.dynamicFields.map((f) => f.fieldId));
    cursor = p.hasNextPage ? p.cursor : null;
  } while (cursor);
  return ids;
}

// ------------------------------------------------------------------ op 20, 21, 22

console.log('== ops 20-22: walrusos Computers and Vaults');
const computers = await allOfType(`${PKG}::computer::Computer`);
info(`${computers.length} Computer(s) of ${PKG} on mainnet: ${computers.join(', ')}`);
const sessions = [];
const stakingId = nsa(config.networkConfig('mainnet').walrus.packageConfig.stakingPoolId);
const [staking] = await bcsOf([stakingId]);
const walrusPkg = /^(0x[0-9a-f]{64})::staking::Staking$/.exec(normalizeStructTag(staking.type))[1];
const blobType = `${walrusPkg}::blob::Blob`;
for (const cid of computers) {
  const [co] = await bcsOf([cid]);
  const r = okOut(call(20, concat(hex32(PKG), obj0(co.objectBcs))), `op 20 ${cid}`);
  const h = r.head();
  const lc = { computerId: nsa(h.id), vaultId: nsa(r.id()), serial: Number(r.u64()), name: r.str(), artSvg: r.str(), owner: h.ownerKind === 0 ? nsa(h.ownerAddr) : null };
  const tc = vaultTs.decodeComputer(cid, co.content, co.owner);
  const owner = tc.owner;
  const listed = owner ? (await vaultTs.listComputers('mainnet', owner)).find((x) => x.computerId === nsa(cid)) : null;
  check(r.done && headMatches(h, co) && j(lc) === j(tc) && (!listed || j(listed) === j(tc)),
    `op 20 Computer ${cid.slice(0, 10)}… #${lc.serial} "${lc.name}": vault ${lc.vaultId.slice(0, 10)}…, owner ${lc.owner?.slice(0, 10)}…, art ${lc.artSvg.length} chars, as decodeComputer${listed ? ' and listComputers' : ''}`);
  if (j(lc) !== j(tc)) info(`lean ${j(lc)}\n      ts   ${j(tc)}`);

  const [vo] = await bcsOf([lc.vaultId]);
  const rv = okOut(call(21, concat(hex32(PKG), obj0(vo.objectBcs))), `op 21 ${lc.vaultId}`);
  const vh = rv.head();
  const lv = { vaultId: nsa(vh.id), computerId: nsa(rv.id()), keyEpoch: Number(rv.u64()), sealedMasterKey: rv.lenBytes(), session: nsa(rv.id()) };
  lv.balancesBagId = nsa(rv.id());
  const balancesSize = rv.u64();
  lv.allowancesTableId = nsa(rv.id());
  const allowancesSize = rv.u64();
  const nTypes = rv.u32();
  const allowanceTypes = Array.from({ length: nTypes }, () => rv.str());
  lv.objectsBagId = nsa(rv.id());
  const objectsSize = rv.u64();
  lv.manifest = { blobId: td.decode(rv.lenBytes()), seq: Number(rv.u64()) };
  lv.machine = { blobId: td.decode(rv.lenBytes()), seq: Number(rv.u64()) };
  lv.quotaBytes = rv.u64();
  lv.usedBytes = rv.u64();
  lv.version = String(vh.version);
  const tv = await vaultTs.readVault('mainnet', lc.vaultId);
  const raw = vaultTs.VaultBcs.parse(vo.content);
  const pick = (v) => j({ vaultId: v.vaultId, computerId: v.computerId, keyEpoch: v.keyEpoch, sealedMasterKey: v.sealedMasterKey, session: v.session, manifest: v.manifest, machine: v.machine, quotaBytes: v.quotaBytes, usedBytes: v.usedBytes, balancesBagId: v.balancesBagId, allowancesTableId: v.allowancesTableId, objectsBagId: v.objectsBagId, version: v.version });
  check(rv.done && headMatches(vh, vo) && pick(lv) === pick(tv) && String(balancesSize) === raw.balances.size && String(allowancesSize) === raw.allowances.size && String(objectsSize) === raw.objects.size && j(allowanceTypes) === j(raw.allowance_types.map((t) => t.name)),
    `op 21 Vault ${lc.vaultId.slice(0, 10)}… v${lv.version}: session ${lv.session.slice(0, 10)}…, manifest #${lv.manifest.seq}, machine #${lv.machine.seq}, ${lv.usedBytes}/${lv.quotaBytes} bytes, bags ${balancesSize}/${allowancesSize}/${objectsSize}, as readVault`);
  if (pick(lv) !== pick(tv)) info(`lean ${pick(lv)}\n      ts   ${pick(tv)}`);
  sessions.push(lv.session);

  // op 22 kind 0: balances
  const balIds = await fieldIds(lv.balancesBagId);
  const balObjs = await bcsOf(balIds);
  const kind = (k, parent, now, objs) => concat(u8(k), hex32(parent), hex32(PKG), u64(now), str(blobType), objList(objs.map((o) => o.objectBcs)));
  const rb = okOut(call(22, kind(0, lv.balancesBagId, 0n, balObjs)), 'op 22 balances');
  const lb = {};
  const nb = rb.u32();
  for (let i = 0; i < nb; i++) {
    rb.head();
    rb.str();
    const coin = rb.str();
    lb[coin] = rb.u64();
  }
  const tb = await vaultTs.readBalances('mainnet', tv);
  const sortObj = (o) => j(Object.fromEntries(Object.entries(o).sort()));
  check(rb.done && sortObj(lb) === sortObj(tb), `op 22 balances: ${Object.entries(lb).map(([k, v]) => `${v} ${k.split('::').pop()}`).join(', ')}, as readBalances`);
  if (sortObj(lb) !== sortObj(tb)) info(`lean ${sortObj(lb)}\n      ts   ${sortObj(tb)}`);

  // op 22 kind 1: allowances, at three clocks (now, before and after a window roll)
  const alIds = await fieldIds(lv.allowancesTableId);
  const alObjs = await bcsOf(alIds);
  const readAl = (now) => {
    const ra = okOut(call(22, kind(1, lv.allowancesTableId, now, alObjs)), 'op 22 allowances');
    const n = ra.u32();
    const out = [];
    for (let i = 0; i < n; i++) {
      ra.head();
      ra.str();
      out.push({ coinType: ra.str(), perWindow: ra.u64(), windowMs: ra.u64(), windowStartMs: ra.u64(), drawn: ra.u64(), available: ra.u64(), drawnNow: ra.u64(), perDay: ra.u64() });
    }
    if (!ra.done) throw new Error('trailing bytes');
    return out.sort((a, b) => (a.coinType < b.coinType ? -1 : 1));
  };
  const nowMs = Date.now();
  const first = readAl(BigInt(nowMs));
  const clocks = [nowMs, 0, ...first.flatMap((a) => [Number(a.windowStartMs), Number(a.windowStartMs + a.windowMs) - 1, Number(a.windowStartMs + a.windowMs)])];
  let allSame = true;
  for (const t of clocks) {
    const lx = readAl(BigInt(t));
    const la = lx.map(({ drawnNow, perDay, ...rest }) => rest);
    const ta = (await vaultTs.readAllowances('mainnet', tv, t)).sort((a, b) => (a.coinType < b.coinType ? -1 : 1));
    // os.ts lockedVaultStatus / session.ts: "used today" is 0 once the window rolled; the cap per day
    for (const a of lx) {
      const rolled = t >= Number(a.windowStartMs + a.windowMs);
      const usedTs = rolled ? 0n : a.drawn;
      const perDayTs = a.windowMs === 0n ? 0n : (a.perWindow * 86_400_000n) / a.windowMs;
      const perDayFloat = (Number(a.perWindow) * (86_400_000 / Number(a.windowMs))) / 1e9;
      if (a.drawnNow !== usedTs || a.perDay !== perDayTs || Math.abs(Number(a.perDay) / 1e9 - perDayFloat) > 1e-9 * Math.max(1, perDayFloat)) {
        allSame = false;
        info(`at ${t}: ${a.coinType} drawnNow ${a.drawnNow} (ts ${usedTs}), perDay ${a.perDay} (ts ${perDayFloat})`);
      }
    }
    if (j(la) !== j(ta)) {
      allSame = false;
      info(`at ${t}: lean ${j(la)}\n      ts   ${j(ta)}`);
    }
  }
  check(allSame, `op 22 allowances at ${clocks.length} clocks (now, 0, each window's start, end-1, end), with drawn-now and per-day as lockedVaultStatus: ${first.map((a) => `${a.coinType.split('::').pop()} ${a.perWindow}/${a.windowMs}ms drawn ${a.drawn} available ${a.available}`).join('; ')}, as readAllowances`);

  // op 22 kind 2: custody blobs (the status-4 loop fetches the children)
  let ids = await fieldIds(lv.objectsBagId);
  let rc;
  let rounds = 0;
  for (;;) {
    rounds++;
    const objs = await bcsOf(ids);
    rc = call(22, kind(2, lv.objectsBagId, 0n, objs));
    if (rc.status !== 4) break;
    ids = ids.concat(needIds(rc.out));
  }
  const rr = okOut(rc, 'op 22 custody');
  const n = rr.u32();
  const lcb = [];
  for (let i = 0; i < n; i++) {
    const objectId = nsa(rr.id());
    const blobId = rr.bytes(32);
    let u = 0n;
    for (let k = 31; k >= 0; k--) u = (u << 8n) | BigInt(blobId[k]);
    const size = rr.u64();
    const endEpoch = rr.u32();
    const storageSize = rr.u64();
    const cert = rr.u8();
    const ce = rr.u32();
    lcb.push({ objectId, blobIdU256: u, size, endEpoch, storageSize, certifiedEpoch: cert ? ce : null, deletable: rr.u8() === 1, sessionKey: rr.u8() === 1 });
  }
  const tcb = await vaultTs.readCustodyBlobs('mainnet', tv, blobType);
  const byId = (a, b) => (a.objectId < b.objectId ? -1 : 1);
  check(rr.done && j(lcb.sort(byId)) === j(tcb.sort(byId)),
    `op 22 custody: ${lcb.length} Walrus blobs of ${objectsSize} objects (${rounds} calls, ${ids.length} objects), ${lcb.filter((b) => b.sessionKey).length} by the session, as readCustodyBlobs`);
  if (j(lcb) !== j(tcb)) info(`lean ${j(lcb)}\n      ts   ${j(tcb)}`);
}

// ------------------------------------------------------------------ op 23, 25

console.log('== ops 23 and 25: coins and address balances');
const accType = `0x2::dynamic_field::Field<0x2::accumulator::Key<0x2::balance::Balance<${SUI}>>, 0x2::accumulator::U128>`;
let withBalance = [];
try {
  const d = await gql(`{ objects(filter: {type: "${accType}"}, first: 3) { nodes { address asMoveObject { contents { bcs } } } } }`);
  withBalance = d.objects.nodes.map((n) => nsa(toHex(Buffer.from(n.asMoveObject.contents.bcs, 'base64').subarray(32, 64))));
} catch (e) {
  info(`no address-balance holders from GraphQL (${e.message.slice(0, 80)})`);
}
const owners = [...new Set([DEPLOYER, ...sessions, ...withBalance].map((x) => nsa(x)))];
info(`owners: ${owners.join(", ")}`);
for (const owner of owners) {
  for (const coin of [SUI, WAL]) {
    const coinIds = [];
    let tsSum = 0n;
    let cursor = null;
    do {
      const p = await plain.core.listCoins({ owner, coinType: coin, cursor });
      for (const c of p.objects) {
        coinIds.push(c.objectId);
        tsSum += BigInt(c.balance);
      }
      cursor = p.hasNextPage ? p.cursor : null;
    } while (cursor);
    const cobjs = await bcsOf(coinIds);
    const r = okOut(call(23, concat(str(coin), hex32(owner), objList(cobjs.map((o) => o.objectBcs)))), 'op 23');
    const nc = r.u32();
    let sum = 0n;
    for (let i = 0; i < nc; i++) {
      r.id();
      r.u64();
      sum += r.u64();
    }
    const total = r.u64();
    check(r.done && nc === coinIds.length && total === sum && total === tsSum, `op 23 ${owner.slice(0, 10)}… ${coin.split('::').pop()}: ${nc} coins, ${total} total, as suiBalance's listCoins sum (${tsSum})`);

    // op 25: the address balance
    const keyType = `0x2::accumulator::Key<0x2::balance::Balance<${coin}>>`;
    const accId = deriveDynamicFieldID('0xacc', TypeTagSerializer.parseFromStr(keyType), bcs.Address.serialize(owner).toBytes());
    const [acc] = await src.fetchMany([accId]);
    const present = !acc.error;
    const r25 = okOut(call(25, concat(str(coin), hex32(owner), present ? concat(u8(1), obj0(acc.objectBcs)) : u8(0))), 'op 25');
    const lo = r25.u64();
    const hi = r25.u64();
    const lb = (hi << 64n) | lo;
    const tbal = await resolveTs.addressBalance(plain.core, owner, coin);
    check(r25.done && lb === tbal, `op 25 ${owner.slice(0, 10)}… ${coin.split('::').pop()}: address balance ${lb} (${present ? 'accumulator object present' : 'no accumulator object'}), as addressBalance`);
  }
}

// ------------------------------------------------------------------ op 26

console.log('== op 26: the model SharedBlobs');
const models = JSON.parse(readFileSync(path.join(WEB, '../models/walrus-models.json'), 'utf8'));
const pieces = Object.values(models.models).flatMap((m) => m.pieces);
const sbIds = pieces.map((p) => nsa(p.sharedBlobObject));
const sbObjs = await bcsOf(sbIds);
const req26 = concat(hex32(stakingId), obj0(staking.objectBcs), objList(sbObjs.map((o) => o.objectBcs)));
const r26 = okOut(call(26, req26), 'op 26');
const lpkg = nsa(r26.id());
const n26 = r26.u32();
let same = 0;
const bad = [];
for (let k = 0; k < n26; k++) {
  const h = r26.head();
  const blob = r26.lenBytes();
  const funds = r26.u64();
  const o = sbObjs[k];
  // what ai/sharedBlob.ts verifySharedBlobPiece decides from the same object
  let t;
  try {
    if (normalizeStructTag(o.type) !== normalizeStructTag(`${walrusPkg}::shared_blob::SharedBlob`)) throw new Error('type');
    if (o.owner.$kind !== 'Shared') throw new Error('not shared');
    t = sharedTs.splitSharedBlob(o.content);
    if (nsa(toHex(t.uid)) !== nsa(o.objectId)) throw new Error('uid');
  } catch (e) {
    t = { error: e.message };
  }
  if (!t.error && headMatches(h, o) && toHex(blob) === toHex(t.blob) && funds === t.funds) same++;
  else bad.push(o.objectId);
}
const fundsTotal = sbObjs.reduce((s, o) => s + sharedTs.splitSharedBlob(o.content).funds, 0n);
check(r26.done && lpkg === walrusPkg && n26 === sbIds.length && same === sbIds.length,
  `op 26: ${same}/${sbIds.length} SharedBlobs give the same Blob bytes, funds and head as splitSharedBlob (one call, ${req26.length} bytes in, ${times[26].at(-1).ms.toFixed(2)} ms); Walrus package ${lpkg.slice(0, 10)}…; funds ${fundsTotal} FROST in all`);
if (bad.length) info(`differ: ${bad.join(', ')}`);
// one tampered byte in a SharedBlob's funds is a different number, a byte cut is a refusal
{
  const cut = new Uint8Array(sbObjs[0].objectBcs.subarray(0, sbObjs[0].objectBcs.length - 1));
  const rr = call(26, concat(hex32(stakingId), obj0(staking.objectBcs), objList([cut])));
  check(rr.status === 2, `op 26 refuses a SharedBlob cut by one byte: ${td.decode(rr.out).slice(0, 80)}`);
  const other = call(26, concat(hex32(sbIds[0]), obj0(staking.objectBcs), objList([])));
  check(other.status === 2, `op 26 refuses a staking object under another id: ${td.decode(other.out).slice(0, 80)}`);
}

// ------------------------------------------------------------------ op 27

console.log('== op 27: the Sui system state');
for (let attempt = 1; attempt <= 3; attempt++) {
  src.clear();
  const [w] = await bcsOf(['0x5']);
  const ver = sysTs.systemStateVersion(w.content);
  const fid = deriveDynamicFieldID('0x5', 'u64', bcs.u64().serialize(ver).toBytes());
  const [f] = await bcsOf([fid]);
  const r = okOut(call(27, concat(obj0(w.objectBcs), obj0(f.objectBcs))), 'op 27');
  const U = () => String(r.u64());
  const l = {
    epoch: U(), protocolVersion: U(), systemStateVersion: U(), referenceGasPrice: U(), epochStartTimestampMs: U(), safeMode: r.u8() === 1,
    safeModeStorageRewards: U(), safeModeComputationRewards: U(), safeModeStorageRebates: U(), safeModeNonRefundableStorageFee: U(),
    parameters: { epochDurationMs: U(), stakeSubsidyStartEpoch: U(), maxValidatorCount: U(), minValidatorJoiningStake: U(), validatorLowStakeThreshold: U(), validatorLowStakeGracePeriod: U() },
    storageFund: { totalObjectStorageRebates: U(), nonRefundableBalance: U() },
    stakeSubsidy: { balance: U(), distributionCounter: U(), currentDistributionAmount: U(), stakeSubsidyPeriodLength: U(), stakeSubsidyDecreaseRate: r.u16() },
  };
  const validators = r.u32();
  const fieldVersion = U();
  const t = sysTs.decodeSystemState(f.content.subarray(40), ver);
  const keys = (o) => j(o, Object.keys(o));
  const flat = (s) => j({ ...s, parameters: { ...s.parameters }, storageFund: { ...s.storageFund }, stakeSubsidy: { ...s.stakeSubsidy } });
  const tsPick = { epoch: t.state.epoch, protocolVersion: t.state.protocolVersion, systemStateVersion: t.state.systemStateVersion, referenceGasPrice: t.state.referenceGasPrice, epochStartTimestampMs: t.state.epochStartTimestampMs, safeMode: t.state.safeMode, safeModeStorageRewards: t.state.safeModeStorageRewards, safeModeComputationRewards: t.state.safeModeComputationRewards, safeModeStorageRebates: t.state.safeModeStorageRebates, safeModeNonRefundableStorageFee: t.state.safeModeNonRefundableStorageFee, parameters: t.state.parameters, storageFund: t.state.storageFund, stakeSubsidy: t.state.stakeSubsidy };
  const server = await plain.core.getCurrentSystemState().catch(() => null);
  const s = server?.systemState;
  if (s && s.epoch !== l.epoch) {
    info('the epoch changed while reading; again');
    continue;
  }
  check(r.done && flat(l) === flat(tsPick) && validators === t.validators && fieldVersion === String(f.version),
    `op 27: epoch ${l.epoch}, protocol ${l.protocolVersion}, gas price ${l.referenceGasPrice}, ${validators} validators, epoch start ${l.epochStartTimestampMs}, as decodeSystemState (all ${Object.keys(l).length} groups of fields)`);
  if (flat(l) !== flat(tsPick)) info(`lean ${flat(l)}\n      ts   ${flat(tsPick)}`);
  if (s) check(s.epoch === l.epoch && String(s.referenceGasPrice) === l.referenceGasPrice && String(s.protocolVersion) === l.protocolVersion, `op 27 agrees with the node's GetEpoch answer (epoch ${s.epoch}, gas price ${s.referenceGasPrice})`);
  // a one-byte tamper of the inner field's contents is refused (layout or id check)
  const bad = new Uint8Array(f.objectBcs);
  bad[bad.length - 60] ^= 0xff;
  const rb = call(27, concat(obj0(w.objectBcs), obj0(bad)));
  info(`tampered inner field: status ${rb.status}${rb.status ? ` (${td.decode(rb.out).slice(0, 60)})` : ' (a different number: object BCS alone is not proof; tag 1 proofs are)'}`);
  break;
}

for (const [op, ts] of Object.entries(times)) {
  const ms = ts.map((t) => t.ms).sort((a, b) => a - b);
  console.log(`op ${op}: ${ms.length} calls, median ${ms[Math.floor(ms.length / 2)].toFixed(3)} ms, max ${ms.at(-1).toFixed(3)} ms, largest input ${Math.max(...ts.map((t) => t.bytes))} bytes`);
}
console.log(`${passes} passed, ${fails} failed`);
process.exit(fails ? 1 : 0);
