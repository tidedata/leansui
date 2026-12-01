import Fast
import Sys
import Encoding.Bcs
import Encoding.Hex
import Encoding.Base58
import Encoding.Base64
import Encoding.Zstd
import Encoding.Json
import Encoding.JwtJson
import Net.Https
import Net.GrpcWeb
import Sui.Types
import Sui.Checkpoint
import Sui.Convert
import Sui.Digest
import Sui.Bundle
import Sui.ObjectVerify
import Sui.Store
import Sui.ExecGas
import Sui.Exec
import Sui.ExecParallel

/-!
# Verified On-Demand Historical Package & Dynamic-Field Child Fetcher (`Sui.HistoryFetch`)

Resolves missing Move packages (external packages, transitive linkage dependencies, and
historical system packages `0x1`/`0x2`/`0x3`/`0xb`/`0xdee9`), missing input objects,
missing dynamic-field child objects (`ObjectRuntime` reads bounded by parent `rootVersion`),
and missing address-balance accumulator fields on demand during `leansui replay` and
`leansui follow --execute`.

## Zero-Trust Cryptographic Security Model

Every byte received from Sui gRPC-web (`--rpc`), archival GraphQL (`--graphql`), or public
checkpoint archives (`--archive`) is treated as **100% untrusted**. Before any fetched object
or package is admitted into `ReplayEnv` or persisted into `--store`'s history cache, it MUST
pass one of two cryptographic proofs:

1. **Certified Checkpoint Digest Proof (`verifyAgainstCertifiedDigest`)**: when the current
   BLS-certified checkpoint's `TransactionEffects` (`ObjectIn::Exist` or `ReadOnlyRoot`) or
   `TransactionData` already pins `(id, version, expectedDigest)`, verify `parseObjectBcs`,
   exact `(id, version)`, and `BLAKE2b-256("Object::" ++ raw) == expectedDigest`.
2. **Full Light-Mode BLS12-381 Quorum Proof (`Sui.verifyObject` / `verifyFetchedObjectFromCheckpointBlob`)**:
   when no digest is present in the current checkpoint (e.g., external Move packages,
   transitive dependencies, system packages, or read-only dynamic-field children), verify
   the complete cryptographic chain anchored at `mainnetGenesisDigest`:
   - `CheckpointSummary` + `AuthorityStrongQuorumSignInfo` BLS12-381 >= 2/3 stake quorum
     under the genesis-chained `TrustedCommittee` for that checkpoint's epoch;
   - `BLAKE2b-256("CheckpointContents::" ++ contentsBcs) == summary.content_digest`;
   - `BLAKE2b-256("TransactionEffects::" ++ effectsBcs)` present in `CheckpointContents`;
   - `TransactionEffects` outputs `(id, version, objectDigest, owner)`;
   - `BLAKE2b-256("Object::" ++ objectBcs) == objectDigest`, matching `(id, version, owner, prevTx)`.

Any tampered object, version mismatch, wrong object ID, tampered effects, or invalid BLS
certificate is **refused** (`stats.refused += 1`) and never cached or executed.
-/

namespace Sui
namespace HistoryFetch

open Sui
open Sui.Exec

-- ============================================================================
-- Pure Helpers: Roaring Bitmap, ISO-8601 Timestamp, Hex/ID Formatting
-- ============================================================================

def defaultRpcUrl : String := "https://fullnode.mainnet.sui.io"
def defaultGraphqlUrl : String := "https://graphql.mainnet.sui.io/graphql"
def defaultArchiveHost : String := "checkpoints.mainnet.sui.io"

def idDeepBook : ByteArray := Id.run do
  let mut b := Fast.zeroed 32 32
  b := b.set! 30 0xde
  b := b.set! 31 0xe9
  return b

private def optU64EqHF (a b : Option UInt64) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

/-- Encodes a sorted array of validator committee indices (`< 65536`, `<= 150` members)
into canonical RoaringBitmap portable format accepted by `Bitmap.validate` and
`Sui.quorumSignInfo`. -/
def encodeSignersRoaring (signers : Array UInt16) : ByteArray := Id.run do
  if signers.size == 0 then
    let mut b := ByteArray.emptyWithCapacity 8
    b := Fast.push32 b 12346
    b := Fast.push32 b 0
    return b
  let n := signers.size
  let mut b := ByteArray.emptyWithCapacity (16 + n * 2)
  b := Fast.push32 b 12346             -- SERIAL_COOKIE_NO_RUNCONTAINER
  b := Fast.push32 b 1                 -- 1 container (key = 0)
  b := b.push 0 |>.push 0              -- key = 0 (u16 LE)
  let cardM1 := (n - 1).toUInt64
  b := b.push (cardM1 &&& 0xff).toUInt8
  b := b.push ((cardM1 >>> 8) &&& 0xff).toUInt8
  b := Fast.push32 b 16                -- offset of container 0 payload
  for i in [0:n] do
    let v := signers[i]!.toUInt64
    b := b.push (v &&& 0xff).toUInt8
    b := b.push ((v >>> 8) &&& 0xff).toUInt8
  return b

private def parseDecDigits (b : ByteArray) (off len : Nat) : Option Nat := Id.run do
  if off + len > b.size || len == 0 then return none
  let mut acc : Nat := 0
  for i in [0:len] do
    let c := b[off + i]!
    if c < 48 || c > 57 then return none
    acc := acc * 10 + (c - 48).toNat
  return some acc

/-- Parses an ISO-8601 UTC timestamp (`YYYY-MM-DDTHH:MM:SS(.mmm)?Z`) into Unix epoch
milliseconds using Howard Hinnant's exact civil-date formula. -/
def parseIso8601Ms (s : String) : Option UInt64 := Id.run do
  let b := s.toUTF8
  if b.size < 20 then return none
  if b[4]! != 45 || b[7]! != 45 || (b[10]! != 84 && b[10]! != 116) ||
     b[13]! != 58 || b[16]! != 58 then
    return none
  let mut yr : Nat := 0
  match parseDecDigits b 0 4 with | some v => yr := v | none => return none
  let mut mo : Nat := 0
  match parseDecDigits b 5 2 with | some v => mo := v | none => return none
  let mut da : Nat := 0
  match parseDecDigits b 8 2 with | some v => da := v | none => return none
  let mut hh : Nat := 0
  match parseDecDigits b 11 2 with | some v => hh := v | none => return none
  let mut mm : Nat := 0
  match parseDecDigits b 14 2 with | some v => mm := v | none => return none
  let mut ss : Nat := 0
  match parseDecDigits b 17 2 with | some v => ss := v | none => return none
  if yr < 1970 || mo < 1 || mo > 12 || da < 1 || da > 31 || hh > 23 || mm > 59 || ss > 60 then
    return none
  let mut ms : Nat := 0
  let mut pos : Nat := 19
  if pos < b.size && b[pos]! == 46 then
    pos := pos + 1
    let mut digits : Nat := 0
    while pos < b.size && b[pos]! >= 48 && b[pos]! <= 57 do
      if digits < 3 then
        ms := ms * 10 + (b[pos]! - 48).toNat
      digits := digits + 1
      pos := pos + 1
    while digits < 3 do
      ms := ms * 10
      digits := digits + 1
  -- Howard Hinnant days-from-civil (exact for yr >= 1970)
  let yAdj := if mo <= 2 then yr - 1 else yr
  let era := yAdj / 400
  let yoe := yAdj - era * 400
  let mAdj := if mo > 2 then mo - 3 else mo + 9
  let doy := (153 * mAdj + 2) / 5 + da - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  let totalDays := era * 146097 + doe
  if totalDays < 719468 then return none
  let days := totalDays - 719468
  let secs := days * 86400 + hh * 3600 + mm * 60 + ss
  return some (secs * 1000 + ms).toUInt64

-- ============================================================================
-- Pure Cryptographic Verification Core (Zero I/O, Offline-Testable)
-- ============================================================================

/-- Cryptographically verify raw BCS `Object` bytes against an already-certified
`(expectedId, expectedVer, expectedDigest)` from a BLS-certified checkpoint's
`TransactionEffects` (`ObjectIn::Exist` / `ReadOnlyRoot`) or `TransactionData`.

Refuses malformed BCS, wrong object ID, wrong version, or any digest mismatch
(`BLAKE2b-256("Object::" ++ objectBcs) != expectedDigest`). -/
def verifyAgainstCertifiedDigest
    (objectBcs expectedId : ByteArray)
    (expectedVer : Option UInt64)
    (expectedDigest : ByteArray) : ObjectVerifyResult := Id.run do
  if expectedId.size != 32 then
    return .err .objectIdMismatch
  if expectedDigest.size != 32 then
    return .err .objectDigestMismatch
  let mut po : ParsedObject := default
  match Sui.parseObjectBcs objectBcs with
  | some p => po := p
  | none => return .err (.parseError "invalid Object BCS")
  if !(bytesEq po.id expectedId) then
    return .err .objectIdMismatch
  match expectedVer with
  | some wantV =>
    if po.version != wantV then
      return .err (.versionMismatch wantV po.version)
  | none => pure ()
  let actualDig := Sui.objectDigest objectBcs ⟨0, objectBcs.size⟩
  if !(bytesEq actualDig expectedDigest) then
    return .err .objectDigestMismatch
  return .ok ⟨
    po.id, po.version, actualDig, po.owner, po.ownerBcs, po.typeTag,
    po.bcsContents, po.previousTransaction, po.storageRebate,
    po.hasPublicTransfer, po.isPackage, 0, 0
  ⟩

/-- Full light-mode BLS12-381 cryptographic verification of a fetched object against
a genesis-anchored `TrustedCommittee`, checkpoint summary + quorum signature + contents,
and transaction effects (`Sui.verifyObject`). -/
def verifyFetchedObjectProof
    (tc : TrustedCommittee)
    (summaryBcs sigBcs contentsBcs effectsBcs objectBcs : ByteArray)
    (expectedId : Option ByteArray)
    (expectedVer : Option UInt64) : ObjectVerifyResult :=
  Sui.verifyObject tc summaryBcs sigBcs contentsBcs effectsBcs objectBcs expectedId expectedVer

/-- Full cryptographic verification of a fetched `objectBcs` against a raw checkpoint blob
(`0x01 ++ BCS(CheckpointData)`) under a genesis-anchored `TrustedCommittee`.
Locates the certifying transaction matching `object.previous_transaction` inside the
checkpoint blob and invokes `Sui.verifyObject` (full BLS12-381 + digest chain). -/
def verifyFetchedObjectFromCheckpointBlob
    (tc : TrustedCommittee)
    (cpBlob objectBcs : ByteArray)
    (expectedId : Option ByteArray)
    (expectedVer : Option UInt64) : ObjectVerifyResult := Id.run do
  let mut po : ParsedObject := default
  match Sui.parseObjectBcs objectBcs with
  | some p => po := p
  | none => return .err (.parseError "invalid Object BCS")
  let ixRes := Sui.index cpBlob
  if ixRes.err != 0 then
    return .err (.parseError ("invalid checkpoint blob: " ++ Bcs.errName ixRes.err))
  let ix := ixRes.idx
  let summaryBcs := ix.summary.bytes cpBlob
  let sigBcs := ix.sig.bytes cpBlob
  let contentsBcs := ix.contents.bytes cpBlob
  -- Locate the transaction matching `po.previousTransaction`
  let mut effBcs := ByteArray.empty
  let mut foundTx := false
  for ti in [0:ix.txs.size] do
    let tx := ix.txs[ti]!
    let eff := tx.effects.bytes cpBlob
    let er := Sui.effectsRefs eff ⟨0, eff.size⟩
    if er.txDigest + 32 <= eff.size && Fast.sameAt eff er.txDigest po.previousTransaction 0 32 then
      effBcs := eff
      foundTx := true
      break
  if !foundTx then
    return .err .txNotInCheckpoint
  return Sui.verifyObject tc summaryBcs sigBcs contentsBcs effBcs objectBcs expectedId expectedVer

/-- Extracts all transitive dependency storage IDs (`linkage[i].upgradedId`) from a verified
`MovePackage` BCS object so the fetcher can resolve the complete package closure. -/
def extractPackageLinkageIds (raw : ByteArray) : Array ByteArray := Id.run do
  match MovePackageView.parseFromObject raw with
  | none => return #[]
  | some pv =>
    let mut out : Array ByteArray := Array.emptyWithCapacity pv.linkage.size
    for i in [0:pv.linkage.size] do
      let dep := pv.linkage[i]!.info.upgradedId
      let mut seen := false
      for j in [0:out.size] do
        if bytesEq out[j]! dep then seen := true; break
      if !seen then out := out.push dep
    return out

-- ============================================================================
-- Zero-AST JSON Navigator (for Archival GraphQL Responses)
-- ============================================================================

/-- Given `objOff` pointing to `{` (or leading whitespace before `{`), finds top-level field
`key` in that JSON object and returns the byte offset of its value (past whitespace). -/
def jsonField (b : ByteArray) (objOff : Nat) (key : String) : Option Nat := Id.run do
  let mut i := JwtJson.ws b objOff
  if i >= b.size || b[i]! != 123 then return none -- '{'
  i := JwtJson.ws b (i + 1)
  if i < b.size && b[i]! == 125 then return none  -- '{}'
  let want := key.toUTF8
  while i < b.size do
    i := JwtJson.ws b i
    if i >= b.size || b[i]! != 34 then return none
    let ks := JwtJson.str b (i + 1) true
    if !ks.ok then return none
    i := JwtJson.ws b ks.pos
    if i >= b.size || b[i]! != 58 then return none -- ':'
    let valPos := JwtJson.ws b (i + 1)
    if ks.bytes.size == want.size && Fast.sameAt ks.bytes 0 want 0 want.size then
      return some valPos
    let after := JwtJson.skipValue b valPos
    if after == 0 then return none
    i := JwtJson.ws b (after - 1)
    if i >= b.size then return none
    if b[i]! == 44 then       -- ','
      i := i + 1
    else if b[i]! == 125 then -- '}'
      return none
    else
      return none
  return none

/-- Extracts a JSON string at `valOff` (returns `none` for `null` or non-string). -/
def jsonGetString (b : ByteArray) (valOff : Nat) : Option String :=
  let i := JwtJson.ws b valOff
  if i >= b.size || b[i]! != 34 then none
  else
    let r := JwtJson.str b (i + 1) true
    if !r.ok then none else some (String.fromUTF8! r.bytes)

/-- Extracts a `UInt64` from either a JSON integer (`123`) or a quoted decimal string (`"123"`). -/
def jsonGetU64 (b : ByteArray) (valOff : Nat) : Option UInt64 := Id.run do
  let mut i := JwtJson.ws b valOff
  if i >= b.size then return none
  let quoted := b[i]! == 34
  if quoted then i := i + 1
  if i >= b.size || b[i]! < 48 || b[i]! > 57 then return none
  let mut acc : UInt64 := 0
  while i < b.size && b[i]! >= 48 && b[i]! <= 57 do
    acc := acc * 10 + (b[i]! - 48).toUInt64
    i := i + 1
  if quoted && (i >= b.size || b[i]! != 34) then return none
  return some acc

/-- Extracts a JSON array of `UInt16` integers (`[0, 2, 3, ...]`, e.g. `signersMap`). -/
def jsonGetU16Array (b : ByteArray) (valOff : Nat) : Option (Array UInt16) := Id.run do
  let mut i := JwtJson.ws b valOff
  if i >= b.size || b[i]! != 91 then return none -- '['
  i := JwtJson.ws b (i + 1)
  let mut out : Array UInt16 := #[]
  if i < b.size && b[i]! == 93 then return some out -- '[]'
  while i < b.size do
    i := JwtJson.ws b i
    if i >= b.size || b[i]! < 48 || b[i]! > 57 then return none
    let mut v : Nat := 0
    while i < b.size && b[i]! >= 48 && b[i]! <= 57 do
      v := v * 10 + (b[i]! - 48).toNat
      i := i + 1
    if v > 65535 then return none
    out := out.push v.toUInt16
    i := JwtJson.ws b i
    if i >= b.size then return none
    if b[i]! == 44 then
      i := i + 1
    else if b[i]! == 93 then
      return some out
    else
      return none
  return none

/-- Returns the byte offset of the first element in a JSON array `[elem, ...]`. -/
def jsonFirstArrayElem (b : ByteArray) (valOff : Nat) : Option Nat :=
  let i := JwtJson.ws b valOff
  if i >= b.size || b[i]! != 91 then none
  else
    let j := JwtJson.ws b (i + 1)
    if j >= b.size || b[j]! == 93 then none
    else some j

private def jsonIsNull (b : ByteArray) (valOff : Nat) : Bool :=
  let i := JwtJson.ws b valOff
  i + 4 <= b.size && Fast.sameAt b i "null".toUTF8 0 4

-- ============================================================================
-- Fetcher Configuration, Statistics & State
-- ============================================================================

structure Config where
  enabled : Bool
  rpcUrl : String
  graphqlUrl : String
  archiveHost : String
  verbose : Bool
  deriving Inhabited

def Config.default : Config :=
  ⟨true, defaultRpcUrl, defaultGraphqlUrl, defaultArchiveHost, false⟩

def Config.offline : Config :=
  ⟨false, defaultRpcUrl, defaultGraphqlUrl, defaultArchiveHost, false⟩

structure FetchStats where
  pkgsVerified : Nat
  objsVerified : Nat
  childrenVerified : Nat
  verifiedByBls : Nat
  verifiedByDigest : Nat
  cacheHits : Nat
  refused : Nat
  notFound : Nat
  netRequests : Nat
  lastError : String
  deriving Inhabited

def FetchStats.empty : FetchStats :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, ""⟩

def FetchStats.describe (s : FetchStats) : String :=
  s!"auto-fetch: {s.pkgsVerified} pkgs, {s.objsVerified} objs, {s.childrenVerified} children verified " ++
  s!"(BLS: {s.verifiedByBls}, digest: {s.verifiedByDigest}, cache: {s.cacheHits}, refused: {s.refused}, net: {s.netRequests})"

structure EpochMeta where
  epoch : UInt64
  rgp : UInt64
  startMs : UInt64
  deriving Inhabited

structure NotFoundKey where
  id : ByteArray
  verOpt : Option UInt64
  bound : UInt64
  atCkpt : Option UInt64
  deriving Inhabited

structure Fetcher where
  cfg : Config
  bd : Bundle
  /-- Number of bundle entries `[0, bundleVerifiedUpTo)` already BLS-verified from `mainnetGenesisDigest`. -/
  bundleVerifiedUpTo : Nat
  /-- Verified `TrustedCommittee`s cached by epoch. -/
  committees : Array TrustedCommittee
  /-- Optional read-only primary `--store` (never written so follower ECMH stays untouched). -/
  readStore : Option Sui.Store.Store
  /-- Optional writable history cache store (`<store>/history-cache`, `trackEcmh = false`). -/
  cacheStore : Option Sui.Store.Store
  /-- Persistent keep-alive HTTPS client for GraphQL endpoint. -/
  gqlHttps : Option Https.Client
  gqlPath : String
  /-- Persistent keep-alive gRPC-web client (fallback). -/
  grpcClient : Option GrpcWeb.Client
  /-- Persistent keep-alive HTTPS client for public checkpoint archive (fallback). -/
  archiveHttps : Option Https.Client
  /-- Epochs for which system packages (`0x1`, `0x2`, `0x3`, `0xb`, `0xdee9`) have been synced. -/
  syncedSysEpochs : Array UInt64
  /-- Cached `(epoch, rgp, epochStartMs)`. -/
  epochMetas : Array EpochMeta
  /-- Negative cache so genuinely absent dynamic fields never loop. -/
  notFoundCache : Array NotFoundKey
  /-- In-memory verified checkpoint blob cache `(seq, blob)` (bounded LRU). -/
  ckptBlobs : Array (UInt64 × ByteArray)
  stats : FetchStats

/-- Creates a `Fetcher`. If `bundleVerifiedUpTo == bd.entries.size` (e.g. caller ran
`Walkers.run`), every historical epoch committee `0..bd.entries.size` is available in <1ms.
Otherwise, committees are verified lazily from `mainnetGenesisDigest` on first BLS proof. -/
def Fetcher.create
    (cfg : Config)
    (bd : Bundle)
    (bundleVerifiedUpTo : Nat)
    (initialCommittees : Array TrustedCommittee)
    (readStore : Option Sui.Store.Store)
    (cacheStore : Option Sui.Store.Store) : Fetcher :=
  let (gqlCli, gqlPath) :=
    if !cfg.enabled then (none, "/graphql")
    else
      let ep := GrpcWeb.parseUrl cfg.graphqlUrl
      if !ep.ok then (none, "/graphql")
      else
        let hc := { Https.Client.create ep.host with port := ep.port, maxBody := 64 * 1024 * 1024 }
        (some hc, if ep.basePath == "" then "/graphql" else ep.basePath)
  let grpcCli := if !cfg.enabled then none else GrpcWeb.Client.create cfg.rpcUrl
  let archCli :=
    if !cfg.enabled || cfg.archiveHost == "" then none
    else some { Https.Client.create cfg.archiveHost with maxBody := 64 * 1024 * 1024 }
  ⟨cfg, bd, bundleVerifiedUpTo, initialCommittees, readStore, cacheStore,
   gqlCli, gqlPath, grpcCli, archCli, #[], #[], #[], #[], FetchStats.empty⟩

/-- Flushes the writable history cache store and closes all open network connections. -/
def Fetcher.close (f : Fetcher) : IO Unit := do
  match f.gqlHttps with
  | some hc => let _ ← Https.disconnect hc
  | none => pure ()
  match f.grpcClient with
  | some gc => let _ ← gc.close
  | none => pure ()
  match f.archiveHttps with
  | some ac => let _ ← Https.disconnect ac
  | none => pure ()
  match f.cacheStore with
  | some cs =>
    let _ ← Sui.Store.flush cs
    Sui.Store.closeReadOnly cs
  | none => pure ()

-- ============================================================================
-- HTTP/1.1 Keep-Alive GraphQL & Archive Transport (Untrusted Raw Bytes)
-- ============================================================================

private def buildJsonPostReq (host : String) (port : UInt16) (path : String) (body : ByteArray) : ByteArray :=
  let hostHdr := if port == 443 then host else s!"{host}:{port}"
  let head :=
    s!"POST {path} HTTP/1.1\r\n" ++
    s!"Host: {hostHdr}\r\n" ++
    "User-Agent: lean-sui-client\r\n" ++
    "Content-Type: application/json\r\n" ++
    s!"Content-Length: {body.size}\r\n" ++
    "Accept: application/json\r\n" ++
    "Accept-Encoding: identity\r\n" ++
    "Connection: keep-alive\r\n\r\n"
  head.toUTF8 ++ body

/-- Sends a GraphQL query over persistent TLS 1.3 HTTP/1.1 (`{"query": ...}`).
Returns `(some respBody, "", f')` or `(none, errMsg, f')`. -/
def gqlPost (f0 : Fetcher) (query : String) : IO (Option ByteArray × String × Fetcher) := do
  if !f0.cfg.enabled then
    return (none, "offline", f0)
  match f0.gqlHttps with
  | none => return (none, s!"invalid GraphQL URL '{f0.cfg.graphqlUrl}'", f0)
  | some hc0 =>
    let payload := ("{\"query\":" ++ Json.quote query ++ "}").toUTF8
    let reqBytes := buildJsonPostReq hc0.host hc0.port f0.gqlPath payload
    let mut hc := hc0
    let mut resp : Https.Response := Https.failed "unreachable"
    for _ in [0:2] do
      let deadline ← hc.deadline
      let reused := hc.connected
      if !hc.connected then
        let (why, hc1) ← Https.connectBy hc deadline
        hc := hc1
        if why != "" then
          let fOut := { f0 with gqlHttps := some hc, stats := { f0.stats with netRequests := f0.stats.netRequests + 1, lastError := why } }
          return (none, why, fOut)
      let (r, hc1) ← Https.exchangeBy hc reqBytes deadline
      hc := hc1
      resp := r
      if r.ok || !reused then break
      hc ← Https.disconnect hc
    let f1 := { f0 with gqlHttps := some hc, stats := { f0.stats with netRequests := f0.stats.netRequests + 1 } }
    if !resp.ok then
      return (none, resp.err, { f1 with stats := { f1.stats with lastError := resp.err } })
    if resp.status != 200 then
      let msg := s!"HTTP {resp.status} from {f0.cfg.graphqlUrl}"
      return (none, msg, { f1 with stats := { f1.stats with lastError := msg } })
    return (some resp.body, "", f1)

/-- Downloads and decompresses a raw checkpoint blob (`0x01 ++ BCS(CheckpointData)`) from
`https://<archiveHost>/<seq>.binpb.zst`, caching it in memory. -/
def fetchArchiveCheckpointBlob (f0 : Fetcher) (seq : UInt64) : IO (Option ByteArray × Fetcher) := do
  -- Check in-memory cache first
  for i in [0:f0.ckptBlobs.size] do
    if f0.ckptBlobs[i]!.1 == seq then
      return (some f0.ckptBlobs[i]!.2, f0)
  -- Check genesis in bundle
  if seq == 0 && f0.bd.genesis.len > 0 then
    let gBlob := f0.bd.genesis.bytes f0.bd.data
    return (some gBlob, f0)
  if !f0.cfg.enabled then
    return (none, f0)
  match f0.archiveHttps with
  | none => return (none, f0)
  | some ac0 =>
    let path := s!"/{seq}.binpb.zst"
    let (resp, ac1) ← Https.get ac0 path
    let mut f := { f0 with archiveHttps := some ac1, stats := { f0.stats with netRequests := f0.stats.netRequests + 1 } }
    if !resp.ok || resp.status != 200 then
      return (none, f)
    let rawZst := resp.body
    let proto :=
      if rawZst.size >= 4 && Fast.le32 rawZst 0 == 0xFD2FB528 then
        let (decBytes, decErr) := Zstd.decompress rawZst
        if decErr != "" then ByteArray.empty else decBytes
      else rawZst
    if proto.size == 0 then return (none, f)
    let conv := Sui.protoToBlob proto
    if conv.err != "" then return (none, f)
    let blob := conv.blob
    let mut cache1 : Array (UInt64 × ByteArray) := #[]
    let startC := if f.ckptBlobs.size >= 16 then 1 else 0
    for ci in [startC:f.ckptBlobs.size] do
      cache1 := cache1.push f.ckptBlobs[ci]!
    f := { f with ckptBlobs := cache1.push (seq, blob) }
    return (some blob, f)

-- ============================================================================
-- Epoch Metadata (`rgp`, `epochStartMs`)
-- ============================================================================

/-- Fetches `(referenceGasPrice, epochStartMs)` for `epoch`, caching per epoch. -/
def fetchEpochMeta (f0 : Fetcher) (epoch : UInt64) : IO (Option (UInt64 × UInt64) × Fetcher) := do
  for i in [0:f0.epochMetas.size] do
    let em := f0.epochMetas[i]!
    if em.epoch == epoch then
      return (some (em.rgp, em.startMs), f0)
  if epoch == 0 then
    let f1 := { f0 with epochMetas := f0.epochMetas.push ⟨0, 1000, 0⟩ }
    return (some (1000, 0), f1)
  if !f0.cfg.enabled then
    return (none, f0)
  let q := "{ epoch(epochId: " ++ toString epoch ++ ") { referenceGasPrice startTimestamp } }"
  let (bodyOpt, _, f1) ← gqlPost f0 q
  match bodyOpt with
  | none => return (none, f1)
  | some body =>
    let mut rgpOpt : Option UInt64 := none
    let mut tsOpt : Option UInt64 := none
    match jsonField body 0 "data" with
    | some dOff =>
      match jsonField body dOff "epoch" with
      | some eOff =>
        if !(jsonIsNull body eOff) then
          match jsonField body eOff "referenceGasPrice" with
          | some rOff => rgpOpt := jsonGetU64 body rOff
          | none => pure ()
          match jsonField body eOff "startTimestamp" with
          | some tOff =>
            match jsonGetString body tOff with
            | some tsStr => tsOpt := parseIso8601Ms tsStr
            | none => pure ()
          | none => pure ()
      | none => pure ()
    | none => pure ()
    match rgpOpt with
    | none => return (none, f1)
    | some rgp =>
      let startMs := match tsOpt with | some t => t | none => 0
      let f2 := { f1 with epochMetas := f1.epochMetas.push ⟨epoch, rgp, startMs⟩ }
      return (some (rgp, startMs), f2)

-- ============================================================================
-- Genesis-Anchored TrustedCommittee Cache & Live BLS Handoffs
-- ============================================================================

private def findCachedCommittee (coms : Array TrustedCommittee) (epoch : UInt64) : Option TrustedCommittee := Id.run do
  for i in [0:coms.size] do
    if coms[i]!.epoch == epoch then return some coms[i]!
  return none

private def highestCachedCommittee (coms : Array TrustedCommittee) : Option TrustedCommittee := Id.run do
  let mut best : Option TrustedCommittee := none
  for i in [0:coms.size] do
    let c := coms[i]!
    match best with
    | none => best := some c
    | some b => if c.epoch > b.epoch then best := some c
  return best

private def cacheCommittee (f : Fetcher) (tc : TrustedCommittee) : Fetcher :=
  match findCachedCommittee f.committees tc.epoch with
  | some _ => f
  | none => { f with committees := f.committees.push tc }

/-- Parses `(summaryBcs, sigBcs)` from a GraphQL `Checkpoint` JSON object containing
`summaryBcs` and `validatorSignatures { epoch { epochId } signature signersMap }`. -/
private def parseGqlCheckpointCert (body : ByteArray) (ckOff : Nat) : Option (ByteArray × ByteArray) := Id.run do
  if jsonIsNull body ckOff then return none
  let mut sumBcs := ByteArray.empty
  match jsonField body ckOff "summaryBcs" with
  | some sOff =>
    match jsonGetString body sOff with
    | some b64 => sumBcs := Base64.decode b64
    | none => return none
  | none => return none
  if sumBcs.size == 0 then return none
  match jsonField body ckOff "validatorSignatures" with
  | none => return none
  | some vsOff =>
    if jsonIsNull body vsOff then return none
    let mut sigEp : UInt64 := 0
    match jsonField body vsOff "epoch" with
    | some epOff =>
      match jsonField body epOff "epochId" with
      | some idOff =>
        match jsonGetU64 body idOff with
        | some e => sigEp := e
        | none => return none
      | none => return none
    | none => return none
    let mut sig48 := ByteArray.empty
    match jsonField body vsOff "signature" with
    | some sgOff =>
      match jsonGetString body sgOff with
      | some b64 => sig48 := Base64.decode b64
      | none => return none
    | none => return none
    if sig48.size != 48 then return none
    let mut signers : Array UInt16 := #[]
    match jsonField body vsOff "signersMap" with
    | some smOff =>
      match jsonGetU16Array body smOff with
      | some arr => signers := arr
      | none => return none
    | none => return none
    let bitmap := encodeSignersRoaring signers
    let sigBcs := Sui.encodeQuorumSignInfoBcs sigEp sig48 bitmap
    return some (sumBcs, sigBcs)

/-- Advances a `TrustedCommittee` from `tc.epoch` to `targetEpoch` via real BLS12-381
quorum verification of every intermediate end-of-epoch checkpoint (batched GraphQL query
first, falling back to gRPC-web `GetEpoch` + `GetCheckpoint`). -/
private def advanceCommitteeLive (f0 : Fetcher) (tc0 : TrustedCommittee) (targetEpoch : UInt64) :
    IO (CommitteeStepResult × Fetcher) := do
  let mut f := f0
  let mut tc := tc0
  while tc.epoch < targetEpoch do
    -- Try batched GraphQL fetch for up to 16 end-of-epoch checkpoints at once
    let batchEnd : UInt64 :=
      if tc.epoch + 16 < targetEpoch then tc.epoch + 16 else targetEpoch
    let mut q := "{"
    let mut ep := tc.epoch
    let mut idx : Nat := 0
    while ep < batchEnd do
      q := q ++ " e" ++ toString idx ++ ": epoch(epochId: " ++ toString ep ++
           ") { checkpoints(last: 1) { nodes { summaryBcs validatorSignatures { epoch { epochId } signature signersMap } } } }"
      ep := ep + 1
      idx := idx + 1
    q := q ++ " }"
    let (bodyOpt, _, f1) ← gqlPost f q
    f := f1
    let mut progressed := false
    match bodyOpt with
    | some body =>
      match jsonField body 0 "data" with
      | some dOff =>
        let mut bi : Nat := 0
        while tc.epoch < batchEnd do
          let aliasKey := "e" ++ toString bi
          let mut stepped := false
          match jsonField body dOff aliasKey with
          | some eOff =>
            match jsonField body eOff "checkpoints" with
            | some cksOff =>
              match jsonField body cksOff "nodes" with
              | some nOff =>
                match jsonFirstArrayElem body nOff with
                | some nodeOff =>
                  match parseGqlCheckpointCert body nodeOff with
                  | some (sumBcs, sigBcs) =>
                    match tc.advance sumBcs sigBcs with
                    | .ok nextTc =>
                      tc := nextTc
                      f := cacheCommittee f tc
                      stepped := true
                      progressed := true
                    | .err e => return (.err e, f)
                  | none => pure ()
                | none => pure ()
              | none => pure ()
            | none => pure ()
          | none => pure ()
          if !stepped then break
          bi := bi + 1
      | none => pure ()
    | none => pure ()

    if !progressed then
      -- Fallback: gRPC-web GetEpoch + GetCheckpoint
      match f.grpcClient with
      | none =>
        return (.err (.parseError s!"cannot advance committee from epoch {tc.epoch} to {targetEpoch}"), f)
      | some gc0 =>
        let (epInfo, gc1) ← GrpcWeb.getEpoch gc0 tc.epoch
        f := { f with grpcClient := some gc1, stats := { f.stats with netRequests := f.stats.netRequests + 1 } }
        if !epInfo.ok || !epInfo.hasLastCheckpoint then
          return (.err (.parseError s!"GetEpoch({tc.epoch}) failed: {epInfo.err}"), f)
        let (ckResp, gc2) ← GrpcWeb.getCheckpointProto gc1 epInfo.lastCheckpoint false
        f := { f with grpcClient := some gc2, stats := { f.stats with netRequests := f.stats.netRequests + 1 } }
        if !ckResp.ok then
          return (.err (.parseError s!"GetCheckpoint({epInfo.lastCheckpoint}) failed: {ckResp.err}"), f)
        match tc.advanceFromProto ckResp.protoBytes with
        | .err e => return (.err e, f)
        | .ok nextTc =>
          tc := nextTc
          f := cacheCommittee f tc
  return (.ok tc, f)

/-- Returns a genesis-anchored, BLS12-381 verified `TrustedCommittee` for `targetEpoch`. -/
partial def getCommitteeForEpoch (f0 : Fetcher) (targetEpoch : UInt64) : IO (CommitteeStepResult × Fetcher) := do
  match findCachedCommittee f0.committees targetEpoch with
  | some tc => return (.ok tc, f0)
  | none => pure ()

  let mut f := f0
  -- Case 1: targetEpoch is within the verified prefix of the epoch bundle
  if f.bd.err == "" && targetEpoch.toNat <= f.bundleVerifiedUpTo then
    if targetEpoch == 0 then
      let w := Walk.genesis f.bd mainnetGenesisDigest
      if w.err != "" then return (.err (.parseError w.err), f)
      let tc : TrustedCommittee := ⟨w.committee, w.last.sequenceNumber, w.last.digest⟩
      f := cacheCommittee f tc
      return (.ok tc, f)
    else
      match f.bd.nextCommittee (targetEpoch.toNat - 1) with
      | none => return (.err (.parseError s!"bundle entry {targetEpoch - 1} names no next committee"), f)
      | some (com, prev) =>
        match prepare com with
        | none => return (.err (.invalidCommitteeKey com.epoch), f)
        | some pc =>
          let tc : TrustedCommittee := ⟨pc, prev.sequenceNumber, prev.digest⟩
          f := cacheCommittee f tc
          return (.ok tc, f)

  -- Case 2: targetEpoch is inside the bundle, but bundle not yet verified up to targetEpoch
  if f.bd.err == "" && targetEpoch.toNat <= f.bd.entries.size then
    match TrustedCommittee.fromBundleAtEpoch f.bd mainnetGenesisDigest targetEpoch with
    | .err e => return (.err e, f)
    | .ok tc =>
      let newUpTo := if targetEpoch.toNat > f.bundleVerifiedUpTo then targetEpoch.toNat else f.bundleVerifiedUpTo
      f := cacheCommittee { f with bundleVerifiedUpTo := newUpTo } tc
      return (.ok tc, f)

  -- Case 3: targetEpoch is newer than the bundle — start from highest verified committee and advance live
  let mut baseTc : TrustedCommittee := default
  let mut haveBase := false
  match highestCachedCommittee f.committees with
  | some hi =>
    if hi.epoch <= targetEpoch then
      baseTc := hi
      haveBase := true
  | none => pure ()

  if !haveBase then
    if f.bd.err != "" || f.bd.entries.size == 0 then
      return (.err (.parseError "epoch bundle unavailable to anchor committee"), f)
    let topEp := f.bd.entries.size.toUInt64
    let (resTop, f1) ← getCommitteeForEpoch f topEp
    f := f1
    match resTop with
    | .err e => return (.err e, f)
    | .ok tcTop =>
      baseTc := tcTop
      haveBase := true

  if baseTc.epoch == targetEpoch then
    return (.ok baseTc, f)
  if baseTc.epoch > targetEpoch then
    return (.err (.epochMismatch baseTc.epoch targetEpoch), f)
  advanceCommitteeLive f baseTc targetEpoch

-- ============================================================================
-- Local Store Lookup & Verified Persistence
-- ============================================================================

structure FetchReq where
  id : ByteArray
  expectedVer : Option UInt64
  versionBound : UInt64
  expectedDigest : Option ByteArray
  atCheckpoint : Option UInt64
  isPkg : Bool
  isChild : Bool
  deriving Inhabited

private def lookupStoreOne (st : Sui.Store.Store) (id : ByteArray) (verOpt : Option UInt64)
    (bound : UInt64) (isPkg : Bool) : IO (Option ByteArray) := do
  -- Never return arbitrary cached version for mutable system packages without exact version
  if isPkg && isSystemPackage id && verOpt.isNone then
    return none
  match verOpt with
  | some v =>
    return ← Sui.Store.getObjectVersion st id v
  | none =>
    if isPkg then
      return ← Sui.Store.getObject st id
    -- Check live entry in O(1) first
    match st.live.findIdx id with
    | some idx =>
      let e := st.live.entries[idx]!
      if e.alive && e.version <= bound then
        return ← Sui.Store.readObjPayload st e.logOff e.payloadLen
    | none => pure ()
    -- If version table is moderate, scan for highest version <= bound
    if st.versions.entries.size <= 16384 then
      let mut bestV : UInt64 := 0
      let mut bestIdx : Option Nat := none
      for i in [0:st.versions.entries.size] do
        let ve := st.versions.entries[i]!
        if ve.version <= bound && Fast.sameAt ve.id 0 id 0 32 then
          if bestIdx.isNone || ve.version > bestV then
            bestV := ve.version
            bestIdx := some i
      match bestIdx with
      | some bi =>
        let ve := st.versions.entries[bi]!
        return ← Sui.Store.readObjPayload st ve.logOff ve.payloadLen
      | none => return none
    return none

private def lookupLocalStores (f : Fetcher) (req : FetchReq) : IO (Option ByteArray) := do
  let isImmutableKey := req.expectedVer.isSome || (req.isPkg && !(isSystemPackage req.id))
  if isImmutableKey || !f.cfg.enabled then
    match f.cacheStore with
    | some cs =>
      match (← lookupStoreOne cs req.id req.expectedVer req.versionBound req.isPkg) with
      | some raw => return some raw
      | none => pure ()
    | none => pure ()
    match f.readStore with
    | some rs =>
      return ← lookupStoreOne rs req.id req.expectedVer req.versionBound req.isPkg
    | none => return none
  -- Online mutable/rootVersion lookup: only trust a contiguous readStore whose head matches `atCheckpoint`
  match f.readStore, req.atCheckpoint with
  | some rs, some preSeq =>
    if rs.hasHead && rs.headSeq == preSeq then
      return ← lookupStoreOne rs req.id req.expectedVer req.versionBound req.isPkg
    return none
  | _, _ => return none

private def persistVerified (f : Fetcher) (raw : ByteArray) : IO Fetcher := do
  match f.cacheStore with
  | none => return f
  | some cs =>
    let cs1 ← Sui.Store.putObjectRaw cs raw
    return { f with cacheStore := some cs1 }

-- ============================================================================
-- Single & Batched Network Fetch + Cryptographic Verification
-- ============================================================================

private def isNotFoundCached (cache : Array NotFoundKey) (req : FetchReq) : Bool := Id.run do
  for i in [0:cache.size] do
    let k := cache[i]!
    if bytesEq k.id req.id && optU64EqHF k.verOpt req.expectedVer &&
       k.bound == req.versionBound && optU64EqHF k.atCkpt req.atCheckpoint then
      return true
  return false

private def markNotFound (f : Fetcher) (req : FetchReq) : Fetcher :=
  if isNotFoundCached f.notFoundCache req then f
  else
    { f with
      notFoundCache := f.notFoundCache.push ⟨req.id, req.expectedVer, req.versionBound, req.atCheckpoint⟩,
      stats := { f.stats with notFound := f.stats.notFound + 1 } }

private def recordVerifiedStats (f : Fetcher) (req : FetchReq) (byBls : Bool) : Fetcher :=
  let s := f.stats
  let s1 := { s with
    pkgsVerified := if req.isPkg then s.pkgsVerified + 1 else s.pkgsVerified,
    objsVerified := if !req.isPkg && !req.isChild then s.objsVerified + 1 else s.objsVerified,
    childrenVerified := if req.isChild then s.childrenVerified + 1 else s.childrenVerified,
    verifiedByBls := if byBls then s.verifiedByBls + 1 else s.verifiedByBls,
    verifiedByDigest := if !byBls then s.verifiedByDigest + 1 else s.verifiedByDigest
  }
  { f with stats := s1 }

/-- Verifies candidate `objectBcs` using `effectsBcs` + checkpoint `(summaryBcs, sigBcs, contentsBcs)`
from GraphQL (or archive checkpoint blob fallback), with full BLS12-381 quorum proof. -/
private def verifyWithFullBlsProof
    (f0 : Fetcher)
    (req : FetchReq)
    (objectBcs effectsBcs summaryBcs sigBcs contentsBcs : ByteArray)
    (ckptSeqOpt : Option UInt64) : IO (ObjectVerifyResult × Fetcher) := do
  let mut f := f0
  -- Case A: We already have summaryBcs + sigBcs + contentsBcs + effectsBcs from GraphQL!
  if summaryBcs.size > 0 && sigBcs.size > 0 && contentsBcs.size > 0 && effectsBcs.size > 0 then
    let sumHint := Sui.Summary.parse summaryBcs ⟨0, summaryBcs.size⟩
    if !sumHint.ok then
      return (.err (.parseError "failed to parse CheckpointSummary hint"), f)
    let (tcRes, f1) ← getCommitteeForEpoch f sumHint.epoch
    f := f1
    match tcRes with
    | .err e => return (.err e, f)
    | .ok tc =>
      let vr := verifyFetchedObjectProof tc summaryBcs sigBcs contentsBcs effectsBcs objectBcs (some req.id) req.expectedVer
      return (vr, f)

  -- Case B: Fall back to downloading the full checkpoint blob from archive (or gRPC GetCheckpoint)
  match ckptSeqOpt with
  | none => return (.err (.parseError "missing checkpoint sequence for BLS proof"), f)
  | some seq =>
    -- Try gRPC GetCheckpoint first if effectsBcs is present
    if effectsBcs.size > 0 then
      match f.grpcClient with
      | some gc0 =>
        let (ckResp, gc1) ← GrpcWeb.getCheckpointProto gc0 seq true
        f := { f with grpcClient := some gc1, stats := { f.stats with netRequests := f.stats.netRequests + 1 } }
        if ckResp.ok then
          let parts := Sui.unwrapCheckpointProto ckResp.protoBytes
          if parts.ok && parts.hasContents then
            let sumHint := Sui.Summary.parse parts.summaryBcs ⟨0, parts.summaryBcs.size⟩
            if sumHint.ok then
              let (tcRes, f1) ← getCommitteeForEpoch f sumHint.epoch
              f := f1
              match tcRes with
              | .ok tc =>
                let vr := Sui.verifyObjectFromProto tc ckResp.protoBytes effectsBcs objectBcs (some req.id) req.expectedVer
                return (vr, f)
              | .err e => return (.err e, f)
      | none => pure ()
    -- Archive bucket fallback (`https://checkpoints.mainnet.sui.io/<seq>.binpb.zst`)
    let (blobOpt, f2) ← fetchArchiveCheckpointBlob f seq
    f := f2
    match blobOpt with
    | none => return (.err (.parseError s!"failed to fetch certifying checkpoint {seq}"), f)
    | some cpBlob =>
      let ixRes := Sui.index cpBlob
      if ixRes.err != 0 then
        return (.err (.parseError s!"invalid archive checkpoint {seq}"), f)
      let sm := Sui.Summary.parse cpBlob ixRes.idx.summary
      if !sm.ok then
        return (.err (.parseError s!"invalid archive summary {seq}"), f)
      let (tcRes, f3) ← getCommitteeForEpoch f sm.epoch
      f := f3
      match tcRes with
      | .err e => return (.err e, f)
      | .ok tc =>
        let vr := verifyFetchedObjectFromCheckpointBlob tc cpBlob objectBcs (some req.id) req.expectedVer
        return (vr, f)

/-- Fallback single-object fetch over gRPC-web + archive when GraphQL omits or errors on a request. -/
private def fetchSingleFallback (f0 : Fetcher) (req : FetchReq) : IO (Option ByteArray × Fetcher) := do
  let mut f := f0
  let idHex := "0x" ++ Hex.encode req.id
  match f.grpcClient with
  | none => return (none, f)
  | some gc0 =>
    let (objResp, gc1) ← GrpcWeb.getObjectBcs gc0 idHex req.expectedVer
    f := { f with grpcClient := some gc1, stats := { f.stats with netRequests := f.stats.netRequests + 1 } }
    if !objResp.ok then
      return (none, f)
    let raw := objResp.objectBcs
    -- If certified digest is known, verify directly!
    match req.expectedDigest with
    | some dig =>
      match verifyAgainstCertifiedDigest raw req.id req.expectedVer dig with
      | .ok _ =>
        f ← persistVerified f raw
        f := recordVerifiedStats f req false
        return (some raw, f)
      | .err e =>
        f := { f with stats := { f.stats with refused := f.stats.refused + 1, lastError := e.describe } }
        return (none, f)
    | none =>
      -- Parse untrusted prevTx solely as routing hint, then BLS-verify!
      match Sui.parseObjectBcs raw with
      | none =>
        f := { f with stats := { f.stats with refused := f.stats.refused + 1, lastError := "invalid Object BCS from gRPC" } }
        return (none, f)
      | some po =>
        if req.expectedVer.isNone && po.version > req.versionBound then
          return (none, f)
        let prevB58 := Base58.encode po.previousTransaction
        let (txResp, gc2) ← GrpcWeb.getTransactionEffects gc1 prevB58
        f := { f with grpcClient := some gc2, stats := { f.stats with netRequests := f.stats.netRequests + 1 } }
        if !txResp.ok then
          return (none, f)
        let (vr, f1) ← verifyWithFullBlsProof f req raw txResp.effectsBcs ByteArray.empty ByteArray.empty ByteArray.empty (some txResp.checkpoint)
        f := f1
        match vr with
        | .ok _ =>
          f ← persistVerified f raw
          f := recordVerifiedStats f req true
          return (some raw, f)
        | .err e =>
          f := { f with stats := { f.stats with refused := f.stats.refused + 1, lastError := e.describe } }
          return (none, f)

private def buildGqlObjectAlias (aliasName : String) (req : FetchReq) : String :=
  let idHex := "0x" ++ Hex.encode req.id
  let args :=
    match req.expectedVer with
    | some v => "address: \"" ++ idHex ++ "\", version: " ++ toString v
    | none =>
      if req.versionBound < Move.ObjectRuntime.SEQUENCE_NUMBER_MAX && req.versionBound > 0 && !req.isPkg then
        "address: \"" ++ idHex ++ "\", rootVersion: " ++ toString req.versionBound
      else
        match req.atCheckpoint with
        | some seq => "address: \"" ++ idHex ++ "\", atCheckpoint: " ++ toString seq
        | none => "address: \"" ++ idHex ++ "\""
  if req.expectedDigest.isSome then
    aliasName ++ ": object(" ++ args ++ ") { version objectBcs }"
  else
    aliasName ++ ": object(" ++ args ++ ") { version objectBcs previousTransaction { effects { effectsBcs checkpoint { sequenceNumber summaryBcs contentBcs validatorSignatures { epoch { epochId } signature signersMap } } } } }"

/-- Resolves a batch of missing object/package requests:
1. Checks local read/cache stores first (re-verifying against `expectedDigest` when present).
2. Fetches remaining requests via batched archival GraphQL queries (up to 8 per HTTP POST),
   falling back to gRPC-web + public checkpoint archive as needed.
3. Cryptographically verifies EVERY fetched object via `verifyAgainstCertifiedDigest` or
   full BLS12-381 `Sui.verifyObject`. Refuses any unverified or tampered response.
4. Persists verified objects into `cacheStore` and returns `(verifiedId, verifiedRaw)` pairs. -/
def resolveBatch (f0 : Fetcher) (reqs : Array FetchReq) : IO (Array (ByteArray × ByteArray) × Fetcher) := do
  let mut f := f0
  let mut out : Array (ByteArray × ByteArray) := #[]
  let mut netReqs : Array FetchReq := #[]

  -- Step 1: Check negative cache and local stores
  for i in [0:reqs.size] do
    let req := reqs[i]!
    if isNotFoundCached f.notFoundCache req then
      continue
    let localOpt ← lookupLocalStores f req
    let mut hitLocal := false
    match localOpt with
    | some raw =>
      -- Always re-verify against certified digest if we have one!
      match req.expectedDigest with
      | some dig =>
        match verifyAgainstCertifiedDigest raw req.id req.expectedVer dig with
        | .ok _ =>
          out := out.push (req.id, raw)
          f := { f with stats := { f.stats with cacheHits := f.stats.cacheHits + 1 } }
          hitLocal := true
        | .err _ => pure ()
      | none =>
        match Sui.parseObjectBcs raw with
        | some po =>
          if po.version <= req.versionBound then
            out := out.push (req.id, raw)
            f := { f with stats := { f.stats with cacheHits := f.stats.cacheHits + 1 } }
            hitLocal := true
        | none => pure ()
    | none => pure ()
    if !hitLocal then
      netReqs := netReqs.push req

  if netReqs.size == 0 || !f.cfg.enabled then
    return (out, f)

  -- Step 2: Batched GraphQL requests (chunk size 8 to keep responses compact and fast)
  let chunkSize : Nat := 8
  let mut startIdx : Nat := 0
  while startIdx < netReqs.size do
    let endIdx := if startIdx + chunkSize < netReqs.size then startIdx + chunkSize else netReqs.size
    let mut q := "{"
    for k in [startIdx:endIdx] do
      q := q ++ " " ++ buildGqlObjectAlias ("o" ++ toString (k - startIdx)) netReqs[k]!
    q := q ++ " }"

    let (bodyOpt, _, f1) ← gqlPost f q
    f := f1

    match bodyOpt with
    | none =>
      -- GraphQL unavailable: try gRPC fallback for each request in chunk
      for k in [startIdx:endIdx] do
        let req := netReqs[k]!
        let (fbOpt, f2) ← fetchSingleFallback f req
        f := f2
        match fbOpt with
        | some raw => out := out.push (req.id, raw)
        | none => f := markNotFound f req
    | some body =>
      let dataOffOpt := jsonField body 0 "data"
      for k in [startIdx:endIdx] do
        let req := netReqs[k]!
        let aliasName := "o" ++ toString (k - startIdx)
        let mut resolved := false
        let mut sawNull := false
        match dataOffOpt with
        | some dOff =>
          match jsonField body dOff aliasName with
          | some oOff =>
            if jsonIsNull body oOff then
              sawNull := true
            else
              let mut objBcs := ByteArray.empty
              match jsonField body oOff "objectBcs" with
              | some obOff =>
                match jsonGetString body obOff with
                | some b64 => objBcs := Base64.decode b64
                | none => pure ()
              | none => pure ()
              if objBcs.size > 0 then
                match req.expectedDigest with
                | some dig =>
                  match verifyAgainstCertifiedDigest objBcs req.id req.expectedVer dig with
                  | .ok _ =>
                    f ← persistVerified f objBcs
                    f := recordVerifiedStats f req false
                    out := out.push (req.id, objBcs)
                    resolved := true
                  | .err e =>
                    f := { f with stats := { f.stats with refused := f.stats.refused + 1, lastError := e.describe } }
                    if f.cfg.verbose then
                      IO.eprintln s!"auto-fetch REFUSED 0x{Hex.encode req.id}: {e.describe}"
                | none =>
                  -- Extract effectsBcs + checkpoint BLS proof fields
                  let mut effBcs := ByteArray.empty
                  let mut sumBcs := ByteArray.empty
                  let mut sigBcs := ByteArray.empty
                  let mut conBcs := ByteArray.empty
                  let mut ckSeqOpt : Option UInt64 := none
                  match jsonField body oOff "previousTransaction" with
                  | some ptOff =>
                    if !(jsonIsNull body ptOff) then
                      match jsonField body ptOff "effects" with
                      | some efOff =>
                        if !(jsonIsNull body efOff) then
                          match jsonField body efOff "effectsBcs" with
                          | some ebOff =>
                            match jsonGetString body ebOff with
                            | some b64 => effBcs := Base64.decode b64
                            | none => pure ()
                          | none => pure ()
                          match jsonField body efOff "checkpoint" with
                          | some ckOff =>
                            if !(jsonIsNull body ckOff) then
                              match jsonField body ckOff "sequenceNumber" with
                              | some sqOff => ckSeqOpt := jsonGetU64 body sqOff
                              | none => pure ()
                              match jsonField body ckOff "contentBcs" with
                              | some cbOff =>
                                match jsonGetString body cbOff with
                                | some b64 => conBcs := Base64.decode b64
                                | none => pure ()
                              | none => pure ()
                              match parseGqlCheckpointCert body ckOff with
                              | some (sb, sgb) => sumBcs := sb; sigBcs := sgb
                              | none => pure ()
                          | none => pure ()
                      | none => pure ()
                  | none => pure ()
                  let (vr, f2) ← verifyWithFullBlsProof f req objBcs effBcs sumBcs sigBcs conBcs ckSeqOpt
                  f := f2
                  match vr with
                  | .ok v =>
                    if req.expectedVer.isNone && v.version > req.versionBound then
                      f := markNotFound f req
                    else
                      f ← persistVerified f objBcs
                      f := recordVerifiedStats f req true
                      out := out.push (req.id, objBcs)
                      resolved := true
                  | .err e =>
                    f := { f with stats := { f.stats with refused := f.stats.refused + 1, lastError := e.describe } }
                    if f.cfg.verbose then
                      IO.eprintln s!"auto-fetch REFUSED 0x{Hex.encode req.id}: {e.describe}"
          | none => pure ()
        | none => pure ()

        if !resolved then
          if sawNull then
            -- Object genuinely does not exist at that version/rootVersion/checkpoint
            f := markNotFound f req
          else
            -- Try gRPC fallback if GraphQL returned malformed/partial response
            let (fbOpt, f2) ← fetchSingleFallback f req
            f := f2
            match fbOpt with
            | some raw => out := out.push (req.id, raw)
            | none => f := markNotFound f req

    startIdx := endIdx

  return (out, f)

-- ============================================================================
-- System Package Sync & Transitive Package Closure
-- ============================================================================

private def hasSyncedEpoch (eps : Array UInt64) (epoch : UInt64) : Bool := Id.run do
  for i in [0:eps.size] do
    if eps[i]! == epoch then return true
  return false

/-- Ensures system packages (`0x1`, `0x2`, `0x3`, `0xb`, `0xdee9`) active immediately before
checkpoint `ckptSeq` in `epoch` are fetched, BLS12-381 verified, and installed into `env.pkgs`
at `visibleFromEpoch = epoch`. -/
def ensureSystemPackages (f0 : Fetcher) (env0 : ReplayEnv) (epoch ckptSeq : UInt64) :
    IO (ReplayEnv × Fetcher) := do
  if epoch == 0 || !f0.cfg.enabled || hasSyncedEpoch f0.syncedSysEpochs epoch then
    return (env0, f0)
  let preSeq := if ckptSeq > 0 then ckptSeq - 1 else 0
  let sysIds : Array ByteArray :=
    if env0.protocolVersion >= 45 then
      #[idMoveStdlib, idSuiFramework, idSuiSystem, idBridgePkg, idDeepBook]
    else
      #[idMoveStdlib, idSuiFramework, idSuiSystem, idDeepBook]
  let mut reqs : Array FetchReq := Array.emptyWithCapacity sysIds.size
  for i in [0:sysIds.size] do
    reqs := reqs.push ⟨sysIds[i]!, none, Move.ObjectRuntime.SEQUENCE_NUMBER_MAX, none, some preSeq, true, false⟩
  let (fetched, f1) ← resolveBatch f0 reqs
  let mut pc := env0.pkgs
  for i in [0:fetched.size] do
    let (_, raw) := fetched[i]!
    pc := pc.addObject raw epoch
  let f2 := { f1 with syncedSysEpochs := f1.syncedSysEpochs.push epoch }
  return ({ env0 with pkgs := pc }, f2)

private def pushUniqueInputVer (arr : Array InputVersion) (id : ByteArray) (ver : UInt64) : Array InputVersion := Id.run do
  for i in [0:arr.size] do
    if bytesEq arr[i]!.id id then
      return arr.set! i ⟨id, ver⟩
  return arr.push ⟨id, ver⟩

/-- Resolves every missing package (including full transitive `linkage` closure), missing
input object, missing dynamic-field child object, and missing balance accumulator field
reported in `miss`, verifying every fetched byte cryptographically before admitting it
into `env`. Returns `(env', txLoaded', addedCount, f')`. -/
def resolveMissingDeps
    (f0 : Fetcher)
    (env0 : ReplayEnv)
    (miss : MissingDeps)
    (ckptSeq : UInt64)
    (txLoaded0 : Array InputVersion) : IO (ReplayEnv × Array InputVersion × Nat × Fetcher) := do
  if miss.isEmpty then
    return (env0, txLoaded0, 0, f0)
  let preSeq := if ckptSeq > 0 then ckptSeq - 1 else 0
  let mut f := f0
  let mut env := env0
  let mut txLoaded := txLoaded0
  let mut added : Nat := 0

  -- 1. Build initial batch for missing packages, objects, and balance accumulators
  let mut reqs : Array FetchReq := #[]
  for i in [0:miss.packages.size] do
    let pid := miss.packages[i]!
    if (env.pkgs.get pid env.epoch).isNone then
      reqs := reqs.push ⟨pid, none, Move.ObjectRuntime.SEQUENCE_NUMBER_MAX, none, some preSeq, true, false⟩
  for i in [0:miss.objects.size] do
    let mo := miss.objects[i]!
    let alreadyHave :=
      match mo.versionOpt with
      | some v => (env.objs.get mo.id v).isSome
      | none =>
        match env.objs.getAtOrBelow mo.id mo.versionBound with
        | some raw =>
          match ObjectView.parse raw with
          | some ov => ov.version <= mo.versionBound
          | none => false
        | none => false
    if !alreadyHave then
      let isChild := mo.versionOpt.isNone && mo.versionBound < Move.ObjectRuntime.SEQUENCE_NUMBER_MAX
      reqs := reqs.push ⟨mo.id, mo.versionOpt, mo.versionBound, mo.expectedDigest, some preSeq, false, isChild⟩
  for i in [0:miss.balances.size] do
    let (owner, balTyBcs) := miss.balances[i]!
    let fid := balanceAccumulatorFieldId owner balTyBcs
    if (env.objs.getLatest fid).isNone then
      reqs := reqs.push ⟨fid, none, Move.ObjectRuntime.SEQUENCE_NUMBER_MAX, none, some preSeq, false, true⟩

  let mut pkgQueue : Array ByteArray := #[]
  if reqs.size > 0 then
    let (fetched, f1) ← resolveBatch f reqs
    f := f1
    let mut pc := env.pkgs
    let mut objs := env.objs
    for i in [0:fetched.size] do
      let (_, raw) := fetched[i]!
      match ObjectView.parse raw with
      | some ov =>
        if ov.isPackage then
          pc := pc.addObject raw env.epoch
          added := added + 1
          let deps := extractPackageLinkageIds raw
          for di in [0:deps.size] do
            let dep := deps[di]!
            if (pc.get dep env.epoch).isNone then
              pkgQueue := pkgQueue.push dep
        else
          objs := objs.putVersion ov.id ov.version raw
          txLoaded := pushUniqueInputVer txLoaded ov.id ov.version
          added := added + 1
      | none => pure ()
    env := { env with pkgs := pc, objs := objs }

  -- 2. Resolve transitive package linkage dependencies (up to 6 hops)
  let mut hop : Nat := 0
  while pkgQueue.size > 0 && hop < 6 do
    let mut depReqs : Array FetchReq := #[]
    for i in [0:pkgQueue.size] do
      let pid := pkgQueue[i]!
      if (env.pkgs.get pid env.epoch).isNone then
        let mut dup := false
        for j in [0:depReqs.size] do
          if bytesEq depReqs[j]!.id pid then dup := true; break
        if !dup then
          depReqs := depReqs.push ⟨pid, none, Move.ObjectRuntime.SEQUENCE_NUMBER_MAX, none, some preSeq, true, false⟩
    pkgQueue := #[]
    if depReqs.size == 0 then break
    let (fetched, f1) ← resolveBatch f depReqs
    f := f1
    if fetched.size == 0 then break
    let mut pc := env.pkgs
    for i in [0:fetched.size] do
      let (_, raw) := fetched[i]!
      pc := pc.addObject raw env.epoch
      added := added + 1
      let deps := extractPackageLinkageIds raw
      for di in [0:deps.size] do
        let dep := deps[di]!
        if (pc.get dep env.epoch).isNone then
          pkgQueue := pkgQueue.push dep
    env := { env with pkgs := pc }
    hop := hop + 1

  return (env, txLoaded, added, f)

-- ============================================================================
-- Static Checkpoint Pre-Scan & Demand-Driven Verified Checkpoint Replay
-- ============================================================================

private partial def scanTypeTagPkgs (b : ByteArray) (pos : Nat) (acc0 : Array ByteArray) : Array ByteArray × Nat := Id.run do
  if pos >= b.size then return (acc0, pos)
  let t := b[pos]!.toNat
  let p := pos + 1
  if t == 6 then
    return scanTypeTagPkgs b p acc0
  else if t == 7 then
    if p + 32 > b.size then return (acc0, b.size)
    let addr := b.extract p (p + 32)
    let mut acc := acc0
    let mut seen := false
    for i in [0:acc.size] do if bytesEq acc[i]! addr then seen := true; break
    if !seen then acc := acc.push addr
    let rMod := readString b (Bcs.start (p + 32))
    let rName := readString b rMod.cur
    let n := Bcs.length b rName.cur
    let mut curPos := n.cur.pos
    for _ in [0:n.val] do
      let (a1, nxt) := scanTypeTagPkgs b curPos acc
      acc := a1
      curPos := nxt
    return (acc, curPos)
  else
    return (acc0, p)

/-- Scans an indexed checkpoint to collect all statically referenced missing packages and
certified pre-execution input objects (`hints.inputDigests`) so they can be fetched in a
single batched pass before execution begins. -/
private def prescanCheckpointMissing (env : ReplayEnv) (blob : ByteArray) (idx : Sui.Index) : MissingDeps := Id.run do
  let mut m := MissingDeps.empty
  -- Track object IDs created/published earlier in this checkpoint (don't prefetch those from pre-ckpt state)
  let mut producedIds : Array ByteArray := #[]
  for ti in [0:idx.txs.size] do
    let tx := idx.txs[ti]!
    let txDataRaw := tx.data.bytes blob
    let wantEffects := tx.effects.bytes blob
    let hints := parseCertifiedEffectsHints wantEffects
    -- Certified pre-execution input digests (ObjectIn::Exist, ReadOnlyRoot, V1 shared)
    for ii in [0:hints.inputDigests.size] do
      let ref := hints.inputDigests[ii]!
      if (env.objs.get ref.id ref.version).isNone then
        let mut fromEarlier := false
        for pi in [0:producedIds.size] do
          if bytesEq producedIds[pi]! ref.id then fromEarlier := true; break
        if !fromEarlier then
          m := m.addObject ⟨ref.id, some ref.version, ref.version, some ref.digest⟩
    -- Statically referenced Move packages in tx data
    match parseTxData txDataRaw with
    | none => ()
    | some data =>
      let mut pkgs : Array ByteArray := #[]
      match data.kind with
      | .programmable pt =>
        for ci in [0:pt.commands.size] do
          match pt.commands[ci]! with
          | .moveCall pkg _ _ tyArgs _ =>
            pkgs := pkgs.push pkg
            for tai in [0:tyArgs.size] do
              pkgs := (scanTypeTagPkgs tyArgs[tai]! 0 pkgs).1
          | .makeMoveVec tyOpt _ =>
            match tyOpt with
            | some tb => pkgs := (scanTypeTagPkgs tb 0 pkgs).1
            | none => ()
          | .publish _ deps =>
            for di in [0:deps.size] do pkgs := pkgs.push deps[di]!
          | .upgrade _ deps pkg _ =>
            pkgs := pkgs.push pkg
            for di in [0:deps.size] do pkgs := pkgs.push deps[di]!
          | _ => ()
        for ii in [0:pt.inputs.size] do
          match pt.inputs[ii]! with
          | .fundsWithdrawal fw =>
            if fw.typeTagBcs.size > 0 then
              pkgs := (scanTypeTagPkgs fw.typeTagBcs 0 pkgs).1
          | _ => ()
      | .programmableSystem pt =>
        pkgs := #[idMoveStdlib, idSuiFramework]
        for ci in [0:pt.commands.size] do
          match pt.commands[ci]! with
          | .moveCall pkg _ _ tyArgs _ =>
            pkgs := pkgs.push pkg
            for tai in [0:tyArgs.size] do
              pkgs := (scanTypeTagPkgs tyArgs[tai]! 0 pkgs).1
          | _ => ()
      | .randomnessStateUpdate _ _ _ _ => pkgs := #[idMoveStdlib, idSuiFramework, idSuiSystem]
      | .authenticatorStateUpdate _ _ _ _ => pkgs := #[idMoveStdlib, idSuiFramework, idSuiSystem]
      | .endOfEpoch _ | .changeEpoch _ => pkgs := #[idMoveStdlib, idSuiFramework, idSuiSystem]
      | _ => ()
      for pi in [0:pkgs.size] do
        let pid := pkgs[pi]!
        if (env.pkgs.get pid env.epoch).isNone then
          let mut fromEarlier := false
          for qi in [0:producedIds.size] do
            if bytesEq producedIds[qi]! pid then fromEarlier := true; break
          if !fromEarlier then
            m := m.addPackage pid
    -- Record IDs written by this tx so later txs don't prefetch intra-checkpoint outputs
    for oi in [0:tx.outCount] do
      let raw := (idx.objs[tx.outFirst + oi]!).bytes blob
      match ObjectView.parse raw with
      | some ov => producedIds := producedIds.push ov.id
      | none => ()
  return m

/-- Replays every transaction in a verified `CheckpointData` blob (`0x01 ++ BCS`) with automatic
on-demand cryptographically verified fetching of missing historical Move packages, transitive
dependencies, system packages, input objects, dynamic-field children, and address-balance
accumulator fields.

Returns `(report, updatedEnv, updatedFetcher)`. -/
def replayCheckpointAutoFetch
    (f0 : Fetcher)
    (env0 : ReplayEnv)
    (blob : ByteArray)
    (workers : Nat) : IO (CheckpointReplayReport × ReplayEnv × Fetcher) := do
  let emptyPerClass : Array ClassCounts := Array.replicate 11 ⟨0, 0, 0, 0, 0⟩
  let prep0 := prepareCheckpointReplay env0 blob #[]
  if !prep0.ok then
    return (⟨false, 0, 0, 0, 0, 0, 0, 0, emptyPerClass, prep0.errMsg⟩, env0, f0)

  let idx := prep0.idx
  let summary := prep0.summary
  let mut f := f0
  let mut env := prep0.env

  -- Step 1: Sync historical system packages for epoch > 0
  let (envSys, fSys) ← ensureSystemPackages f env summary.epoch summary.sequenceNumber
  env := envSys
  f := fSys

  -- Step 2: Single batched prefetch of all statically known missing packages & certified input digests
  let staticMiss := prescanCheckpointMissing env blob idx
  if !staticMiss.isEmpty then
    let (envPre, _, _, fPre) ← resolveMissingDeps f env staticMiss summary.sequenceNumber #[]
    env := envPre
    f := fPre

  -- Fast parallel path when workers > 1 and offline (or try parallel first, fallback on any miss)
  if workers > 1 && !f.cfg.enabled then
    let rep ← Sui.ExecParallel.replayCheckpointParallel env blob workers
    let envNext := env.withPackagesFromCheckpoint blob
    return (rep, envNext, f)

  -- Step 3: Execute every transaction in checkpoint order with demand-driven fetch-verify-retry
  -- (handles multi-hop dynamic-field children, runtime-discovered packages, and balance accumulators)
  let mut acc := ReplayAcc.init env
  for ti in [0:idx.txs.size] do
    let tx := idx.txs[ti]!
    let txDataRaw := tx.data.bytes blob
    let wantEffects := tx.effects.bytes blob
    let wantEvents : Option ByteArray := if tx.hasEvents then some (tx.events.bytes blob) else none
    let mut directInputs : Array ByteArray := Array.emptyWithCapacity tx.inCount
    for ii in [0:tx.inCount] do
      directInputs := directInputs.push ((idx.objs[tx.inFirst + ii]!).bytes blob)
    let mut wantOutputs : Array ByteArray := Array.emptyWithCapacity tx.outCount
    for oi in [0:tx.outCount] do
      wantOutputs := wantOutputs.push ((idx.objs[tx.outFirst + oi]!).bytes blob)

    let hints := parseCertifiedEffectsHints wantEffects
    let insuffFunds := hints.failed && hints.statusErrorTag == 40
    let mut txLoaded : Array InputVersion := #[]
    let mut finalOut : SingleTxReplayOutcome := ⟨ti, .ptbCoinTransfer, false, false, "", ByteArray.empty, #[], GasCostSummary.zero⟩

    let mut round : Nat := 0
    while round < 64 do
      let res := executeTxFull acc.env txDataRaw directInputs #[] hints txLoaded insuffFunds none
      if res.supported then
        let fxDig := fxDigest res.effectsBcs
        match verifyExecResult res wantEffects wantEvents wantOutputs with
        | none =>
          finalOut := ⟨ti, res.txClass, true, true, "", fxDig, res.writtenObjects, res.gasUsed⟩
          break
        | some diff =>
          finalOut := ⟨ti, res.txClass, true, false, diff, fxDig, #[], res.gasUsed⟩
          -- Mismatch may be due to a missing read-only dynamic-field child or balance accumulator!
          if !res.missing.isEmpty then
            let (envNext, loadedNext, added, fNext) ← resolveMissingDeps f acc.env res.missing summary.sequenceNumber txLoaded
            acc := { acc with env := envNext }
            txLoaded := loadedNext
            f := fNext
            if added > 0 then
              round := round + 1
              continue
          if f.cfg.verbose then
            let stStr := match res.status with
              | .success => "Success"
              | .failure e cmd =>
                let eStr := match e with
                  | .moveAbort loc code =>
                    let fnm := match loc.functionName with | some n => n | none => "?"
                    s!"MoveAbort(0x{Hex.encode loc.moduleAddr}::{loc.moduleName}::{fnm} pc={loc.instruction} code={code})"
                  | .insufficientGas => "InsufficientGas"
                  | .insufficientFundsForWithdraw => "InsufficientFundsForWithdraw"
                  | _ => "Failure"
                let cStr := match cmd with | some c => toString c | none => "none"
                s!"{eStr} cmd={cStr}"
            IO.eprintln s!"  cp {summary.sequenceNumber} tx[{ti}] ({res.txClass.name}) mismatch (round {round}): status={stStr}, gas=({res.gasUsed.computationCost},{res.gasUsed.storageCost},{res.gasUsed.storageRebate},{res.gasUsed.nonRefundableStorageFee}), missing=({res.missing.packages.size}p,{res.missing.objects.size}o,{res.missing.balances.size}b) | {diff}"
          break
      else
        finalOut := ⟨ti, res.txClass, false, false, res.unsupportedReason, ByteArray.empty, #[], res.gasUsed⟩
        if !res.missing.isEmpty then
          let (envNext, loadedNext, added, fNext) ← resolveMissingDeps f acc.env res.missing summary.sequenceNumber txLoaded
          acc := { acc with env := envNext }
          txLoaded := loadedNext
          f := fNext
          if added > 0 then
            round := round + 1
            continue
        if f.cfg.verbose then
          IO.eprintln s!"  cp {summary.sequenceNumber} tx[{ti}] ({res.txClass.name}) unsupported: {res.unsupportedReason}"
        break

    acc := acc.applyOutcome blob idx summary.sequenceNumber prep0.visEp finalOut

  let rep := acc.toReport summary idx.txs.size
  return (rep, acc.env, f)

end HistoryFetch
end Sui
