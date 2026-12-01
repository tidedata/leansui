# Facts ops of `leanverify.wasm` (ops 20–31)

leanverify proves that object and transaction bytes are real (certified checkpoint, contents,
effects, object digest; `docs/OBJECT-VERIFY.md`). The facts ops decide what those bytes *mean* for
WalrusOS: the Computer and its Vault, balances, allowances, custody, coins, DeepBook quotes and the
mint's route, the model SharedBlobs, the Sui system state, Move function signatures, transaction
effects and bodies. The host (TypeScript in WalrusOS) only moves bytes in and out.

Sources: `client/FactsWasm.lean` (dispatch), `lib/Sui/Facts*.lean`. Proofs: `lib/Sui/Facts*Proof.lean`,
`lib/Sui/FactsDeepBookMono.lean` (no `sorry`, no axioms beyond Lean's; `lake build` checks them).
Conformance against mainnet and WalrusOS's TypeScript: `tools/facts/{deepbook,objects,txs}.mjs`;
offline: `tests/wasm/test_facts.mjs`; timing: `tools/facts/bench.mjs`.

## Calling

Export `facts(op: i32, inPtr: i32, inLen: i32) -> i32`, or `run_op(op, inPtr, inLen)` with
`op ≥ 20` (the same function). Input and output buffers as the other ops (`docs/WASM.md`:
`alloc`, `free`, `out_ptr`, `out_len`, `clear_output`).

| status | output |
|---:|---|
| 0 | the facts, encoded as below |
| 1 | UTF-8 message: the request is malformed |
| 2 | UTF-8 message: refused (an object is not what it must be, a proof does not check) |
| 3 | UTF-8 message: no answer (op 24: no route gives WAL for this amount) |
| 4 | `u32 n ++ n × 32-byte object ids`: fetch these (verified) and call again with them added |

## Shared encodings (all integers little-endian)

* `u8 u16 u32 u64`: fixed width. `u128`: 16 bytes.
* `str`, `bytes`: `u32 len ++ len bytes` (`str` is UTF-8).
* `ids`: `u32 n ++ n × 32 bytes`.
* `Obj` (an object a facts op reads): `u8 tag ++ u32 len ++ payload`.
  * tag 0: the object's full BCS (`Object { data, owner, previous_transaction, storage_rebate }`),
    already verified by the caller (op 7, or its cache of verified versions). It is parsed
    strictly (`Sui.parseObjectBcs`, the reader op 7 uses).
  * tag 1: an `SUIOV001` light proof (`docs/OBJECT-VERIFY.md` §2, the request of op 7). It is
    verified inside the call (committee, BLS certificate, contents, effects, object digest) and the
    facts are read from the object it proves.
* `Objs`: `u32 n ++ n × Obj`, to the end of the request.
* `head` (90 bytes): where a fact came from:
  `id(32) ++ u64 version ++ u8 owner_kind ++ owner_addr(32, zero if none) ++ u64 owner_version ++
  u8 checked_here ++ u64 checkpoint`. Owner kinds: 0 address, 1 object (a parent UID), 2 shared,
  3 immutable, 4 consensus address, 5 party. `owner_version`: initial shared version (2) or start
  version (4, 5). `checked_here` 1 and `checkpoint` set for tag 1.
* `owner` (41 bytes, ops 29 and 31): `u8 kind ++ addr(32) ++ u64 version`, kind as above, 255 none.

## The ops

| op | name | TypeScript it replaces (WalrusOS `web/src/lib/v2`) |
|---:|---|---|
| 20 | Computer | `chain/vault.ts` `ComputerBcs`, `decodeComputer` (`readComputer`, `listComputers`) |
| 21 | Vault | `chain/vault.ts` `VaultBcs`, `decodeVault` (`readVault`) |
| 22 | vault fields | `chain/vault.ts` `readBalances`, `readAllowances` (`available`), `WalrusBlobBcs`, `readCustodyBlobs`; `os.ts` `lockedVaultStatus` and `platform/session.ts` `allow()` (drawn today, per day) |
| 23 | coins | `chain/vault.ts` `suiBalance`; the coin sum in `chain/resolve.ts` `getBalance` |
| 24 | DeepBook | `chain/deepbook.ts` (all of it: pool and book decoding, `quoteBid`, `quoteAsk`, `baseInForExactTrade`, `quoteSuiToWal`, `quoteSuiToWalViaUsdc`, `planMintSwap`) and `minOutWithSlippage` as `computer.ts` `mint` uses it |
| 25 | address balance | `chain/resolve.ts` `addressBalance` |
| 26 | SharedBlobs | `ai/sharedBlob.ts` `blobBcsLength`, `splitSharedBlob`, `walrusPackage`, the type/owner/UID checks of `verifySharedBlobPiece` |
| 27 | Sui system state | `verify/sysstate.ts` `SuiSystemStateInnerV2`, `systemStateVersion`, `decodeSystemState` |
| 28 | Move functions | `verify/movepkg.ts` `packageModules`, `parseModule`, `moduleFunction` |
| 29 | effects | `verify/effects.ts` `decodeEffects`, `pickAnchor`, `gasOf`; `chain/exec.ts` `createdObjects`' filter; `chain/confirm.ts` `learn` |
| 30 | transaction bodies | `chain/exec.ts` `sameTransaction`; `chain/resolve.ts` `buildVerified`'s gas price, budget and sender reads |
| 31 | owner | `verify/guard.ts` `ownerFromBcs` |

### Op 20: Computer

In: `walrusos package(32) ++ Obj`. Out: `head ++ vault(32) ++ u64 serial ++ bytes name ++ bytes art_svg`.
Decides: exact type `<pkg>::computer::Computer`, strict contents, the UID is the object id. The
owner (the wallet holding the NFT) is in `head`.

### Op 21: Vault

In: `walrusos package(32) ++ Obj`. Out: `head ++ computer(32) ++ u64 key_epoch ++
bytes sealed_master_key ++ session(32) ++ balances_bag(32) ++ u64 size ++ allowances_table(32) ++
u64 size ++ u32 n ++ n × str allowance_type_name ++ objects_bag(32) ++ u64 size ++ bytes manifest_blob ++
u64 manifest_seq ++ bytes machine_blob ++ u64 machine_seq ++ u64 quota_bytes ++ u64 used_bytes`.
Decides: exact type `<pkg>::vault::Vault`, shared, strict contents, UID = id.

### Op 22: vault fields

In: `u8 kind ++ parent(32) ++ walrusos package(32) ++ u64 now_ms ++ str walrus_blob_type ++ Objs`.

* kind 0, balances (the Vault's `Bag`): out `u32 n ++ n × (head ++ str type_name ++ str coin_type ++
  u64 amount)`. Each object exactly `0x2::dynamic_field::Field<0x1::type_name::TypeName,
  0x2::balance::Balance<T>>` owned by `parent`, its id the one its name derives, `T` the type its
  name renders.
* kind 1, allowances (`Table<TypeName, Allowance>`): out `u32 n ++ n × (head ++ str type_name ++
  str coin_type ++ u64 per_window ++ u64 window_ms ++ u64 window_start_ms ++ u64 drawn ++
  u64 available ++ u64 drawn_now ++ u64 per_day)`. `available`: what the session may draw at
  `now_ms` (the whole cap once the window has rolled); `drawn_now`: what was drawn in the window
  holding `now_ms` (0 once rolled); `per_day`: `⌊per_window × 86 400 000 / window_ms⌋`.
* kind 2, custody (`ObjectBag`): out `u32 n ++ n × (object_id(32) ++ blob_id(32, u256 LE) ++
  u64 size ++ u32 end_epoch ++ u64 storage_size ++ u8 certified ++ u32 certified_epoch ++
  u8 deletable ++ u8 by_session)`, the Walrus `Blob`s among the bag's children. Fields must be
  `Field<Wrapper<K>, ID>` under `parent` (`K` = `0x2::object::ID`: deposited by the session;
  `<pkg>::vault::OwnerKey`: by the owner), each child owned by its field. A child not given:
  status 4 with its id.

### Op 23: coins

In: `str coin_type ++ owner(32) ++ Objs`. Out: `u32 n ++ n × (id(32) ++ u64 version ++ u64 balance) ++
u64 total`. Each object exactly `0x2::coin::Coin<T>`, owned by `owner` (address or consensus
address), UID = id; the total refused past `u64`.

### Op 24: DeepBook quotes and the mint's route

In: `u8 mode ++ deepbook_original_package(32) ++ str wal_type ++ str usdc_type ++ pool_WAL_SUI(32) ++
pool_SUI_USDC(32) ++ pool_WAL_USDC(32) ++ u64 amount ++ u64 max_in ++ u64 now_ms ++ u32 slippage_bps ++
ids unavailable ++ Objs`. Start with no objects; each status 4 names what to add (the pools, their
`PoolInner` fields, the book slices the walks reach). An id the caller cannot fetch goes in
`unavailable`: that route then fails instead of the call.

* mode 0, the mint plan for `amount` MIST (SUI_USDC trades whole lots, so the via-usdc route puts
  `lot(amount)` plus its input fee in, at most `max_in`): out `u8 route (0 direct, 1 via-usdc) ++
  u64 sui_in ++ u64 wal_out ++ u64 min_wal_out ++ u64 sui_left ++ u64 usdc_left ++ Route direct ++
  Route via_usdc`. The route is the one with more WAL (a tie goes to direct, one swap);
  `min_wal_out = ⌊wal_out × (10000 − bps) / 10000⌋`. Status 3 when neither route gives WAL.
* mode 1, direct quote with exactly `amount` in; mode 2, via-usdc with exactly `amount` in: out
  one `Route`.

`Route`: `u8 ok ++ (ok = 1: u64 sui_in ++ u64 wal_out ++ u64 sui_left ++ u64 usdc_out ++ u64 usdc_left ++
u8 n ++ n × Hop | ok = 0: str why)`. `Hop`: `pool(32) ++ u8 is_bid ++ u64 amount_in ++ u64 out ++
u64 left ++ u64 taker_fee ++ u64 lot_size ++ u64 min_size ++ u32 fills ++ u32 slices_read ++
u64 inner_version`.

Checked per pool: `Pool<B, Q>` of exactly `<origin>::pool::Pool<B, Q>` and shared; its
`Field<u64, PoolInner<B, Q>>` at the id `(inner.id, inner.version)` derives, owned by it, the
whole `PoolInner` strict, naming the pool; each slice `Field<u64, Slice<u64>>` /
`Field<u64, Slice<Order>>` owned by its BigVector at the id `(tree, index)` derives, strict.

### Op 25: address balance

In: `str coin_type ++ owner(32) ++ u8 present ++ (present = 1: Obj)`. Out: `u128 balance`. The
object must be the one derived from `(0xacc, accumulator::Key<Balance<T>>, owner)`, of exactly
`Field<Key<Balance<T>>, U128>`, naming the owner. `present = 0` (no such object was found;
absence cannot be proven): 0.

### Op 26: SharedBlobs

In: `walrus_staking_id(32) ++ Obj staking ++ Objs`. Out: `walrus_package(32) ++ u32 n ++ n × (head ++
bytes blob_bcs ++ u64 funds)`. The Walrus package is the one defining the verified Staking object
under that id; each object exactly `<walrus>::shared_blob::SharedBlob`, shared, a strict
`SharedBlob { id, blob: Blob, funds: Balance<WAL> }`, UID = id. `blob_bcs` goes to leanwalrus's
`check_blob_object`.

### Op 27: Sui system state

In: `Obj 0x5 ++ Obj inner_field`. Out (u64 unless noted): `epoch, protocol_version,
system_state_version, reference_gas_price, epoch_start_timestamp_ms, u8 safe_mode,
safe_mode_storage_rewards, safe_mode_computation_rewards, safe_mode_storage_rebates,
safe_mode_non_refundable_storage_fee, epoch_duration_ms, stake_subsidy_start_epoch,
max_validator_count, min_validator_joining_stake, validator_low_stake_threshold,
validator_low_stake_grace_period, total_object_storage_rebates, non_refundable_balance,
stake_subsidy_balance, distribution_counter, current_distribution_amount,
stake_subsidy_period_length, u16 stake_subsidy_decrease_rate, u32 active_validators,
inner_field_version`. 0x5 must be `0x3::sui_system::SuiSystemState { id, version = 2 }`, the field
the one `(0x5, version)` derives, `Field<u64, SuiSystemStateInnerV2>`, consumed exactly.

### Op 28: Move function signatures

In: `Obj package ++ u32 n ++ n × (str module ++ str function)`. Out: `head ++ u32 n ++ n × Fn`.
`Fn`: `u8 status` (0 found, 1 no such module, 2 no such function), and for status 0:
`u8 visibility (0 private, 1 public, 2 friend) ++ u8 is_entry ++ u32 t ++ t × u8 abilities
(bits: 1 copy, 2 drop, 4 store, 8 key) ++ u32 p ++ p × Sig ++ u32 r ++ r × Sig`.
`Sig`: `u8 reference (0 none, 1 immutable, 2 mutable) ++ Body`. `Body` (preorder): `u8 tag`, then
1 bool, 2 u8, 3 u16, 4 u32, 5 u64, 6 u128, 7 u256, 8 address (nothing more); 9 vector `++ Body`;
10 datatype `++ str "0x<64 hex>::module::Name" ++ u32 k ++ k × Body`; 11 type parameter `++ u32 index`;
12 unknown (`signer`, or a reference inside another type).
Decides: the object is a package, its module map entry of that name deserializes and
bounds-checks as a Move module (`Move.Format.deserialize`) whose self name is that name, and the
function is defined in it. Each module is deserialized once per call.

### Op 29: transaction effects

In: `u8 form ++ bytes payload`; form 0: the effects BCS (verified by the caller); form 1: an
`SUIOV001` proof, verified here, whose effects are read. Out:

```text
u8  effects_version (1 | 2)          u8  success
u32 error_variant (ExecutionFailureStatus index; 0xffffffff on success)
u8  has_command  u64 command         str message (as the SDK words it; "" on success)
u64 checkpoint (form 1; else 0)      u8  level
level ≥ 1: u64 executed_epoch, u64 computation, u64 storage, u64 rebate, u64 non_refundable,
           u8 net_negative, u64 net_magnitude   (computation + storage − rebate)
           tx_digest(32)
level 2 (V2 effects): u64 lamport_version, u32 n, n × Change, u32 gas_index, u32 anchor_index,
           u32 c, c × u32 created_index          (0xffffffff: none)
Change (197 bytes): object_id(32), u8 input_exists, u64 input_version, input_digest(32),
           owner input_owner, u8 output_state (0 does not exist, 1 object write, 2 package write,
           3 accumulator write), u64 output_version, output_digest(32), owner output_owner,
           u8 id_operation (0 none, 1 created, 2 deleted)
```

`level` 0: the bytes are not one strict `TransactionEffects` value of a layout this reader knows
(only the status was read, as the SDK's `extractStatusFromEffectsBcs`); 1: V1 effects (status,
gas, digest; their changed objects are not read: WalrusOS's own transactions are V2); 2: V2.
`anchor_index`: the gas coin if written, else the first created object write, else the first
object write, else the first package write. `created`: id operation created and output an object
write. MoveAbort messages: `MoveAbort in 2nd command, abort code: 12, in
'0x<pkg>::<module>::<function>' (instruction 31)`; other failures: the variant's name.

### Op 30: transaction bodies

* mode 0: `u8 0 ++ digest(32) ++ bytes signed ++ bytes built` → `u8 same ++ str reason ++ Body
  signed`. Refused (status 2) when `signed` does not hash to `digest`
  (`BLAKE2b-256("TransactionData::" ++ signed)`). `same`: both are strict `TransactionData::V1`
  with the same sender and byte-identical `TransactionKind` (a wallet may re-pick gas, nothing else).
* mode 1: `u8 1 ++ u64 reference_gas_price ++ u64 max_budget ++ bytes built` → `digest(32) ++ Body ++
  u8 price_is_reference ++ u8 budget_within_max ++ u8 sender_not_zero`.

`Body`: `sender(32) ++ gas_owner(32) ++ u64 gas_price ++ u64 gas_budget ++ u32 gas_payments`.

### Op 31: owner

In: `bytes owner_bcs` (a Sui `Owner`, as op 7 returns it). Out: `owner` (41 bytes). The bytes
must be exactly one `Owner` value.

## What is proved

| theorem (file) | statement |
|---|---|
| `Facts.Spec.decodeFull_iff` (`FactsBcsProof`) | for every layout `t`: `decodeFull t b = some v ↔ WT t v ∧ b = enc t v`. Every Move struct the ops decode (Computer, Vault, Allowance, Blob, Storage, SharedBlob, Coin, Pool, PoolInner and all its parts, Slice, Order, Field, SuiSystemStateInnerV2 and its validators) is such a layout, so each reader accepts exactly the canonical BCS of a value: no trailing bytes, no non-shortest ULEB128, no bool/option tag but 0/1, no length past 2^31 − 1, no ill-formed UTF-8 |
| `Facts.Spec.decode_encode`, `Facts.Spec.no_trailing` | decode ∘ encode = id; an encoding with any bytes appended is refused |
| `Facts.U64.mulWide_eq`, `ldiv_eq`, `mulDiv_eq`, `addE_eq`, `mulE_eq`, `divE_eq` (`FactsMathProof`) | the 64-bit-word arithmetic leanc runs equals the `Nat` formulas: `math::mul`, `math::div` (`u128` product, `/ 1e9`, abort when the `as u64` cast does not fit), `u64` `+` with overflow abort |
| `Facts.DB.Spec.quantityOutE_eq` (`FactsDeepBookProof`) | op 24's walk equals `Spec.getQuantityOut`, a line-by-line transcription of DeepBook v3 `book::get_quantity_out` (`pay_with_deep = false`) with `min_slice`, `max_slice`, `next_slice`, `prev_slice`, `find_min_leaf`, `find_max_leaf`, `slice_borrow`, over unbounded `Nat` with every Move abort as `none`, for every book side whose order quantities and ids are `u64` and every `u64` taker fee and input, on the book made of the slices supplied |
| `Facts.DB.Spec.getQuantityOut_ext`, `quantityOutE_real` (`FactsDeepBookMono`) | the answer on the supplied slices is the answer on every book that has those slices unchanged: whenever op 24's walk answers `ok`, Move's `get_quantity_out` on the real book returns the same `(base, quote, deep_fee)` |
| `Facts.DB.pick_best`, `pick_direct`, `pick_via`, `pick_none` (`FactsDeepBookPlanProof`) | the chosen route gives positive WAL, at least as much as every route that was quoted; none is chosen only when no quoted route gives WAL |
| `Facts.DB.minOut_le`, `minOut_eq` | the floor never exceeds the quote; it is `⌊q × (10000 − bps) / 10000⌋` |
| `Facts.Eff.anchor_written`, `anchor_gas`, `anchor_none` (`FactsEffectsProof`) | the anchor is a written object; the gas coin, when written, is the anchor; there is none only when nothing was written |
| `Facts.Eff.first_some`, `first_none` | `first` is the least index passing its test, `none` only when none does |
| `Facts.Eff.netGas_eq`, `netGas_some` | the gas figure is exactly `computation + storage − rebate` as an integer, and is given whenever it fits a `u64` |
| `Facts.drawnNow_add_available` | drawn now + available = the cap (when draws are within it) |

Not proved (stated so nobody assumes it): that the `Ty` layouts transcribe the Move structs
(checked by the conformance runs on every object kind, and by the strict reader refusing any
mismatch in length), that `Spec.getQuantityOut` transcribes the Move source (read side by side:
`deepbookv3` `book.move`, `big_vector.move`, `math.move`, `utils.move`), the op 24 plan's
`baseInForExactTrade` lot sizing (checked against DeepBook's own quote and a simulated mint PTB),
`Move.Format.deserialize` (a port of Mysten's deserializer, conformance-tested in this
repository), and ops 28–31's field offsets (conformance runs).

## Conformance (read-only, Sui mainnet, 2026-11-29)

`node tools/facts/deepbook.mjs`, `node --experimental-test-module-mocks tools/facts/objects.mjs`,
`node --experimental-test-module-mocks tools/facts/txs.mjs` (WalrusOS checkout in `$WALRUSOS_WEB`):

* op 24: on one snapshot of the three pools, plan, both routes and every hop equal to
  `planMintSwap` / `quoteSuiToWal` / `quoteSuiToWalViaUsdc` for 9 amounts from 0.1 to 2,000,000 SUI
  (up to 100 + 100 fills), and floors at 0–10000 bps; quotes equal to DeepBook's own
  `get_quantity_out_input_fee` simulated on mainnet; the WAL a simulated mint PTB deposits equals
  `wal_out` on both routes, and a floor one lot above it aborts (code 12).
* ops 20–23, 25–27: the Genesis Computer, its Vault, its balances, allowances (at 8 clocks) and 7
  custody blobs; coins and address balances of 5 owners; the 141 model SharedBlobs; the system
  state; all equal to the TypeScript.
* op 28: all 2,525 functions of walrusos, DeepBook v9, Walrus, 0x1, 0x2, 0x3 equal to
  `moduleFunction`. Op 29: 194 effects (167 WalrusOS transactions, 27 failed transactions from
  recent checkpoints) equal to `decodeEffects` / `gasOf` / `pickAnchor` / the created filter.
  Op 30: 200 checks against `sameTransaction` and `TransactionDataBuilder`. Op 31: every owner kind.
