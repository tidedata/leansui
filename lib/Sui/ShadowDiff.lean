import Fast
import Encoding.Protobuf
import Sui.RpcProto

/-!
# Live RPC Shadow-Diff & Cutover Readiness Engine (`Sui.ShadowDiff`)

Pure-Lean 4 RPC shadow comparison, Protobuf/JSON normalization, latency histogram,
per-method/aggregate parity accounting, and cutover gate evaluator matching
`zui/tools/shadow/` (`diff.rs`, `mirror.rs`, `README.md`, `MIRROR.md`):

* **Response Normalization (`normalizeHeaders`, `stripIgnoredFields`, `stripIgnoredJsonFields`)**:
  strips benign transport and timing headers (`date`, `x-request-id`,
  `x-sui-timestamp-ms`, `server`, `x-trace-id`, `x-envoy-upstream-service-time`,
  `content-length`, `grpc-encoding`) and volatile method-specific fields
  (e.g. `GetServiceInfoResponse.server`, `next_page_token`, quorum signer sets)
  while preserving every consensus- and state-critical field.
* **Canonical Wire Comparator (`compareProtoFields`, `compareResponses`)**:
  compares `primary` (`lean-sui`) against `reference` (`sui-node`) across both
  gRPC Protobuf (`sui.rpc.v2.*`) and JSON-RPC 2.0, classifying every pair into
  `exactMatch`, `normalizedMatch`, `statusMismatch`, `bodyDivergence`,
  `primaryError`, or `referenceError` with exact first-diff byte offset and
  Protobuf field-number diagnostics.
* **Latency Histogram (`LatencyHist`)**:
  16-bucket microsecond histogram with exact count conservation (`sum(buckets) = total`)
  and monotonically ordered percentiles (`p50 ≤ p95 ≤ p99`).
* **Shadow Statistics & Cutover Gate (`ShadowStats`, `ShadowSession`, `CutoverPolicy`,
  `evaluateCutover`)**:
  tracks per-method and aggregate counters with exact conservation
  (`total = exactMatch + normalizedMatch + statusMismatch + bodyDivergence + primaryErrors + referenceErrors`),
  computes `parityBps` strictly in `[0, 10000]`, and certifies cutover `.ready`
  ONLY when `total ≥ minSamples`, `diverged = 0`, `primaryErrors ≤ maxPrimaryErrors`,
  `p99DeltaUs ≤ maxP99RegressionUs`, and `parityBps ≥ minParityBps`.
-/

namespace Sui.ShadowDiff

-- ============================================================================
-- 1. RPC Protocol, Headers & Response Envelope
-- ============================================================================

/-- Wire protocol of a shadowed RPC call. -/
inductive RpcProtocol where
  | grpcProtobuf
  | jsonRpc2
  deriving Inhabited

def RpcProtocol.toNat (p : RpcProtocol) : Nat :=
  match p with
  | .grpcProtobuf => 0
  | .jsonRpc2 => 1

def RpcProtocol.eq (a b : RpcProtocol) : Bool :=
  a.toNat == b.toNat

def RpcProtocol.name (p : RpcProtocol) : String :=
  match p with
  | .grpcProtobuf => "grpc_protobuf"
  | .jsonRpc2 => "json_rpc_2"

/-- HTTP/2 or gRPC metadata header pair. -/
structure RpcHeader where
  name : String
  value : String
  deriving Inhabited

/-- Captured response from either `primary` (`lean-sui`) or `reference` (`sui-node`). -/
structure RpcResponse where
  protocol : RpcProtocol
  method : String
  /-- HTTP status code (e.g. 200) or gRPC status code (0 = OK). -/
  statusCode : Nat
  /-- False when transport failed (timeout, connection refused, undecodable frame). -/
  transportOk : Bool
  headers : Array RpcHeader
  body : ByteArray
  latencyUs : UInt64
  deriving Inhabited

def RpcResponse.isError (r : RpcResponse) : Bool :=
  !r.transportOk

-- ============================================================================
-- 2. Header & Field Normalization (`normalizeHeaders`, `stripIgnoredFields`)
-- ============================================================================

/-- Converts ASCII uppercase bytes (`'A'..'Z'`) to lowercase (`'a'..'z'`). -/
def asciiLower (s : String) : String := Id.run do
  let raw := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity raw.size
  for i in [0:raw.size] do
    let c := raw[i]!
    if c >= 65 && c <= 90 then
      out := out.push (c + 32)
    else
      out := out.push c
  return String.fromUTF8! out

/-- Benign transport/timing headers stripped before normalized comparison.
Consensus- and state-critical headers (`grpc-status`, `grpc-message`, `content-type`,
`x-sui-chain-id`, `x-sui-epoch`, `x-sui-checkpoint-height`) are NEVER stripped. -/
def isIgnoredHeaderName (lowerName : String) : Bool :=
  lowerName == "date"
  || lowerName == "x-request-id"
  || lowerName == "x-sui-timestamp-ms"
  || lowerName == "server"
  || lowerName == "x-trace-id"
  || lowerName == "x-envoy-upstream-service-time"
  || lowerName == "content-length"
  || lowerName == "grpc-encoding"

/-- Lexicographic byte comparison `a < b` (bounded loop, `leanc`-compatible). -/
def bytesLt (a b : ByteArray) : Bool := Id.run do
  let minLen := if a.size <= b.size then a.size else b.size
  let mut decided : Bool := false
  let mut res : Bool := false
  for i in [0:minLen] do
    if !decided then
      let ca := a[i]!
      let cb := b[i]!
      if ca != cb then
        decided := true
        res := ca < cb
  if decided then
    return res
  else
    return a.size < b.size

def strLt (a b : String) : Bool :=
  bytesLt a.toUTF8 b.toUTF8

def headerLt (a b : RpcHeader) : Bool :=
  if a.name != b.name then strLt a.name b.name
  else strLt a.value b.value

/-- Exact element-wise equality on two header arrays. -/
def headersEq (a b : Array RpcHeader) : Bool := Id.run do
  if a.size != b.size then
    return false
  let mut eq : Bool := true
  for i in [0:a.size] do
    let ha := a[i]!
    let hb := b[i]!
    if ha.name != hb.name || ha.value != hb.value then
      eq := false
  return eq

/-- Strips ignored transport/timing headers, lowercases remaining header names,
and canonically sorts them so benign header reordering never causes false diffs. -/
def normalizeHeaders (headers : Array RpcHeader) : Array RpcHeader := Id.run do
  let mut kept : Array RpcHeader := Array.emptyWithCapacity headers.size
  for i in [0:headers.size] do
    let h := headers[i]!
    let lname := asciiLower h.name
    if !isIgnoredHeaderName lname then
      kept := kept.push ⟨lname, h.value⟩
  -- Deterministic insertion sort (bounded nested loops)
  let n := kept.size
  for i in [1:n] do
    for step in [0:i] do
      let j := i - step
      let prev := kept[j - 1]!
      let cur := kept[j]!
      if headerLt cur prev then
        kept := kept.set! (j - 1) cur
        kept := kept.set! j prev
  return kept

-- ----------------------------------------------------------------------------
-- Protobuf Wire Field Decoding & Stripping
-- ----------------------------------------------------------------------------

/-- Decoded wire-level Protobuf field (field number, wire type, scalar varint or raw bytes). -/
structure ProtoField where
  number : Nat
  wire : Nat
  varint : UInt64
  bytes : ByteArray
  deriving Inhabited

def protoFieldEq (a b : ProtoField) : Bool :=
  a.number == b.number && a.wire == b.wire && a.varint == b.varint && a.bytes == b.bytes

/-- Decodes a Protobuf wire payload into its ordered sequence of `ProtoField`s.
Returns `(true, fields)` iff the entire payload parsed cleanly without truncation or bad tags. -/
def decodeProtoFields (b : ByteArray) : Bool × Array ProtoField := Id.run do
  let mut r := Protobuf.Reader.over b 0 b.size
  let mut fields : Array ProtoField := #[]
  let mut done : Bool := false
  -- Every valid Protobuf field consumes at least 1 byte (its key varint), so `b.size` steps suffice.
  for _ in [0:b.size] do
    if !done then
      if r.atEnd then
        done := true
      else
        let (r2, mf) := Protobuf.next b r
        r := r2
        match mf with
        | none =>
          done := true
        | some f =>
          let payload :=
            if f.wire == 0 then ByteArray.empty
            else b.extract f.off (f.off + f.len)
          fields := fields.push ⟨f.number, f.wire, f.varint, payload⟩
  let ok := !r.bad && r.pos == r.stop
  if ok then
    return (true, fields)
  else
    return (false, #[])

def natArrayContains (arr : Array Nat) (x : Nat) : Bool := Id.run do
  let mut found : Bool := false
  for i in [0:arr.size] do
    if arr[i]! == x then
      found := true
  return found

def strArrayContains (arr : Array String) (x : String) : Bool := Id.run do
  let mut found : Bool := false
  for i in [0:arr.size] do
    if arr[i]! == x then
      found := true
  return found

/-- Removes Protobuf fields whose field number appears in `ignoredFieldNums`,
preserving exact order and values of all consensus/state-critical fields. -/
def stripIgnoredFields (fields : Array ProtoField) (ignoredFieldNums : Array Nat) : Array ProtoField := Id.run do
  let mut out : Array ProtoField := Array.emptyWithCapacity fields.size
  for i in [0:fields.size] do
    let f := fields[i]!
    if !natArrayContains ignoredFieldNums f.number then
      out := out.push f
  return out

-- ----------------------------------------------------------------------------
-- JSON-RPC 2.0 Top-Level Key Normalizer (`stripIgnoredJsonFields`)
-- ----------------------------------------------------------------------------

private def isJsonWs (c : UInt8) : Bool :=
  c == 32 || c == 9 || c == 10 || c == 13

/-- Advances past a JSON string starting at opening quote `pos`, returning index after closing quote. -/
private def scanJsonStringEnd (b : ByteArray) (pos : Nat) : Option Nat := Id.run do
  if pos >= b.size || b[pos]! != 34 then
    return none
  let mut escaped : Bool := false
  let mut result : Option Nat := none
  let rem := b.size - (pos + 1)
  for k in [0:rem] do
    if result.isNone then
      let idx := pos + 1 + k
      let c := b[idx]!
      if escaped then
        escaped := false
      else if c == 92 then
        escaped := true
      else if c == 34 then
        result := some (idx + 1)
  return result

/-- Advances past one balanced JSON value (object, array, string, or primitive) starting at `pos`. -/
private def scanJsonValueEnd (b : ByteArray) (pos : Nat) : Option Nat := Id.run do
  if pos >= b.size then
    return none
  let c0 := b[pos]!
  if c0 == 34 then
    return scanJsonStringEnd b pos
  let mut depth : Nat := 0
  let mut inStr : Bool := false
  let mut escaped : Bool := false
  let mut result : Option Nat := none
  let rem := b.size - pos
  for k in [0:rem] do
    if result.isNone then
      let idx := pos + k
      let c := b[idx]!
      if inStr then
        if escaped then escaped := false
        else if c == 92 then escaped := true
        else if c == 34 then inStr := false
      else if c == 34 then
        inStr := true
      else if c == 123 || c == 91 then
        depth := depth + 1
      else if c == 125 || c == 93 then
        if depth == 0 then
          result := some idx
        else
          depth := depth - 1
          if depth == 0 then
            result := some (idx + 1)
      else if depth == 0 && (c == 44 || isJsonWs c) then
        result := some idx
  if result.isSome then
    return result
  else if !inStr && depth == 0 then
    return some b.size
  else
    return none

private def skipJsonWs (b : ByteArray) (pos : Nat) : Nat := Id.run do
  let mut i := pos
  let mut stopped : Bool := false
  let rem := b.size - pos
  for _ in [0:rem] do
    if !stopped then
      if i < b.size && isJsonWs b[i]! then
        i := i + 1
      else
        stopped := true
  return i

/-- Trims ASCII whitespace from both ends of a JSON byte slice. -/
private def trimJsonBytes (b : ByteArray) : ByteArray := Id.run do
  let s := skipJsonWs b 0
  let mut e := b.size
  let mut stopped : Bool := false
  let rem := b.size - s
  for _ in [0:rem] do
    if !stopped then
      if e > s && isJsonWs b[e - 1]! then
        e := e - 1
      else
        stopped := true
  return b.extract s e

/-- Strips volatile top-level JSON object keys listed in `ignoredKeys` and canonicalizes
inter-field whitespace for JSON-RPC 2.0 responses while leaving `"jsonrpc"`, `"id"`,
`"result"`, and `"error"` intact. Non-object payloads are returned whitespace-trimmed. -/
def stripIgnoredJsonFields (body : ByteArray) (ignoredKeys : Array String) : ByteArray := Id.run do
  let trimmed := trimJsonBytes body
  if trimmed.size < 2 || trimmed[0]! != 123 || trimmed[trimmed.size - 1]! != 125 then
    return trimmed
  let mut pos := skipJsonWs trimmed 1
  let mut out := ByteArray.emptyWithCapacity trimmed.size
  out := out.push 123
  let mut count : Nat := 0
  let mut ok : Bool := true
  let mut done : Bool := false
  for _ in [0:trimmed.size] do
    if !done && ok then
      pos := skipJsonWs trimmed pos
      if pos >= trimmed.size then
        ok := false
      else if trimmed[pos]! == 125 then
        done := true
      else
        match scanJsonStringEnd trimmed pos with
        | none => ok := false
        | some keyEnd =>
          let keyName := String.fromUTF8! (trimmed.extract (pos + 1) (keyEnd - 1))
          let afterKey := skipJsonWs trimmed keyEnd
          if afterKey >= trimmed.size || trimmed[afterKey]! != 58 then
            ok := false
          else
            let valStart := skipJsonWs trimmed (afterKey + 1)
            match scanJsonValueEnd trimmed valStart with
            | none => ok := false
            | some valEnd =>
              if !strArrayContains ignoredKeys keyName then
                if count > 0 then
                  out := out.push 44
                out := out ++ trimmed.extract pos keyEnd
                out := out.push 58
                out := out ++ trimJsonBytes (trimmed.extract valStart valEnd)
                count := count + 1
              let afterVal := skipJsonWs trimmed valEnd
              if afterVal >= trimmed.size then
                ok := false
              else if trimmed[afterVal]! == 44 then
                pos := afterVal + 1
              else if trimmed[afterVal]! == 125 then
                done := true
              else
                ok := false
  if ok && done then
    out := out.push 125
    return out
  else
    return trimmed

/-- Normalization configuration for shadow comparison. -/
structure NormalizeConfig where
  /-- Protobuf field numbers ignored during normalized comparison. -/
  ignoredProtoFields : Array Nat
  /-- Top-level JSON keys ignored during normalized JSON-RPC comparison. -/
  ignoredJsonKeys : Array String
  /-- Whether response headers are compared alongside status and body. -/
  compareHeaders : Bool
  deriving Inhabited

def NormalizeConfig.default : NormalizeConfig :=
  { ignoredProtoFields := #[],
    ignoredJsonKeys := #["x-request-id", "x-sui-timestamp-ms", "timestampMs", "server"],
    compareHeaders := true }

/-- Method-specific normalization rules matching `zui/tools/shadow/src/diff.rs`:
* `GetServiceInfo`: ignores field 4 (`server` identity string) and field 7 (`timestamp`).
* `List*` paginated endpoints: ignores field 2 (`next_page_token`).
* Other methods: compares every field strictly. -/
def NormalizeConfig.forMethod (method : String) : NormalizeConfig :=
  if method == "/sui.rpc.v2.LedgerService/GetServiceInfo" then
    { ignoredProtoFields := #[4, 7],
      ignoredJsonKeys := #["x-request-id", "x-sui-timestamp-ms", "server"],
      compareHeaders := true }
  else if method == "/sui.rpc.v2.StateService/ListOwnedObjects"
      || method == "/sui.rpc.v2.StateService/ListBalances"
      || method == "/sui.rpc.v2.StateService/ListDynamicFields" then
    { ignoredProtoFields := #[2],
      ignoredJsonKeys := #["x-request-id", "x-sui-timestamp-ms", "nextCursor"],
      compareHeaders := true }
  else
    NormalizeConfig.default

-- ============================================================================
-- 3. Canonical Protobuf & Response Comparator (`compareProtoFields`, `compareResponses`)
-- ============================================================================

/-- Classification of a shadow comparison between `primary` (`lean-sui`) and `reference` (`sui-node`). -/
inductive DiffKind where
  | exactMatch
  | normalizedMatch
  | statusMismatch
  | bodyDivergence
  | primaryError
  | referenceError
  deriving Inhabited

def DiffKind.toNat (k : DiffKind) : Nat :=
  match k with
  | .exactMatch => 0
  | .normalizedMatch => 1
  | .statusMismatch => 2
  | .bodyDivergence => 3
  | .primaryError => 4
  | .referenceError => 5

def DiffKind.eq (a b : DiffKind) : Bool :=
  a.toNat == b.toNat

def DiffKind.name (k : DiffKind) : String :=
  match k with
  | .exactMatch => "exact_match"
  | .normalizedMatch => "normalized_match"
  | .statusMismatch => "status_mismatch"
  | .bodyDivergence => "body_divergence"
  | .primaryError => "primary_error"
  | .referenceError => "reference_error"

def DiffKind.isMatch (k : DiffKind) : Bool :=
  match k with
  | .exactMatch => true
  | .normalizedMatch => true
  | _ => false

def DiffKind.isDiverged (k : DiffKind) : Bool :=
  match k with
  | .statusMismatch => true
  | .bodyDivergence => true
  | _ => false

/-- Structured diagnostic returned by `compareResponses`. -/
structure DiffDiagnostic where
  kind : DiffKind
  firstDiffOffset : Option Nat
  firstDiffField : Option Nat
  detail : String
  deriving Inhabited

/-- Returns the first byte offset where `a` and `b` differ, or `none` iff `a == b`. -/
def firstDiffByteOffset (a b : ByteArray) : Option Nat := Id.run do
  let minLen := if a.size <= b.size then a.size else b.size
  let mut found : Option Nat := none
  for i in [0:minLen] do
    if found.isNone && a[i]! != b[i]! then
      found := some i
  if found.isSome then
    return found
  else if a.size != b.size then
    return some minLen
  else
    return none

/-- Canonical field-by-field comparator for decoded Protobuf wire fields.
Returns `none` iff `a` and `b` are identical field-by-field; otherwise returns
`some (fieldIdx, fieldNumber)` at the first divergence. -/
def compareProtoFields (a b : Array ProtoField) : Option (Nat × Nat) := Id.run do
  let minLen := if a.size <= b.size then a.size else b.size
  let mut found : Option (Nat × Nat) := none
  for i in [0:minLen] do
    if found.isNone && !protoFieldEq a[i]! b[i]! then
      found := some (i, a[i]!.number)
  if found.isSome then
    return found
  else if a.size != b.size then
    let fno :=
      if a.size > minLen then a[minLen]!.number
      else if b.size > minLen then b[minLen]!.number
      else 0
    return some (minLen, fno)
  else
    return none

/-- Compares a `primary` (`lean-sui`) response against a `reference` (`sui-node`) response.

Rules (matching `zui/tools/shadow/MIRROR.md` and `diff.rs`):
1. Any transport error (`!transportOk`) is classified as `primaryError` or `referenceError`
   and is NEVER treated as a match.
2. Status codes are checked before body bytes (`statusMismatch`).
3. Identical status, raw body, and (when `compareHeaders = true`) raw headers yield `exactMatch`.
4. Otherwise headers are normalized via `normalizeHeaders` and payloads are normalized via
   `decodeProtoFields` + `stripIgnoredFields` + `compareProtoFields` (Protobuf) or
   `stripIgnoredJsonFields` (JSON-RPC 2.0), yielding `normalizedMatch` if equal or
   `bodyDivergence` with exact first-diff offset and field diagnostics otherwise. -/
def compareResponses (cfg : NormalizeConfig) (primary reference : RpcResponse) : DiffDiagnostic :=
  if !primary.transportOk then
    { kind := .primaryError,
      firstDiffOffset := none,
      firstDiffField := none,
      detail := "primary transport error" }
  else if !reference.transportOk then
    { kind := .referenceError,
      firstDiffOffset := none,
      firstDiffField := none,
      detail := "reference transport error" }
  else if primary.statusCode != reference.statusCode then
    { kind := .statusMismatch,
      firstDiffOffset := none,
      firstDiffField := none,
      detail := "status mismatch" }
  else
    let bodyExact := primary.body == reference.body
    let headersExact := (!cfg.compareHeaders) || headersEq primary.headers reference.headers
    if bodyExact && headersExact then
      { kind := .exactMatch,
        firstDiffOffset := none,
        firstDiffField := none,
        detail := "exact match" }
    else
      let headersNorm :=
        (!cfg.compareHeaders) || headersEq (normalizeHeaders primary.headers) (normalizeHeaders reference.headers)
      if !headersNorm then
        { kind := .bodyDivergence,
          firstDiffOffset := firstDiffByteOffset primary.body reference.body,
          firstDiffField := none,
          detail := "normalized headers diverged" }
      else if bodyExact then
        { kind := .normalizedMatch,
          firstDiffOffset := none,
          firstDiffField := none,
          detail := "matched after header normalization" }
      else
        match primary.protocol, reference.protocol with
        | .grpcProtobuf, .grpcProtobuf =>
          let (okP, fp) := decodeProtoFields primary.body
          let (okR, fr) := decodeProtoFields reference.body
          if okP && okR then
            let np := stripIgnoredFields fp cfg.ignoredProtoFields
            let nr := stripIgnoredFields fr cfg.ignoredProtoFields
            match compareProtoFields np nr with
            | none =>
              { kind := .normalizedMatch,
                firstDiffOffset := none,
                firstDiffField := none,
                detail := "matched after protobuf field normalization" }
            | some (_, fno) =>
              { kind := .bodyDivergence,
                firstDiffOffset := firstDiffByteOffset primary.body reference.body,
                firstDiffField := some fno,
                detail := "protobuf field divergence" }
          else
            { kind := .bodyDivergence,
              firstDiffOffset := firstDiffByteOffset primary.body reference.body,
              firstDiffField := none,
              detail := "protobuf wire decode mismatch" }
        | .jsonRpc2, .jsonRpc2 =>
          let np := stripIgnoredJsonFields primary.body cfg.ignoredJsonKeys
          let nr := stripIgnoredJsonFields reference.body cfg.ignoredJsonKeys
          if np == nr then
            { kind := .normalizedMatch,
              firstDiffOffset := none,
              firstDiffField := none,
              detail := "matched after json normalization" }
          else
            { kind := .bodyDivergence,
              firstDiffOffset := firstDiffByteOffset primary.body reference.body,
              firstDiffField := none,
              detail := "json body divergence" }
        | _, _ =>
          { kind := .bodyDivergence,
            firstDiffOffset := firstDiffByteOffset primary.body reference.body,
            firstDiffField := none,
            detail := "protocol mismatch" }

-- ============================================================================
-- 4. Latency Histogram (`LatencyHist`, `p50`, `p95`, `p99`)
-- ============================================================================

def numLatencyBuckets : Nat := 16

/-- Strictly increasing microsecond upper bounds for the 16 latency buckets
(100 us up to 10 s). -/
def bucketBound (idx : Nat) : UInt64 :=
  if idx == 0 then 100
  else if idx == 1 then 250
  else if idx == 2 then 500
  else if idx == 3 then 1000
  else if idx == 4 then 2500
  else if idx == 5 then 5000
  else if idx == 6 then 10000
  else if idx == 7 then 25000
  else if idx == 8 then 50000
  else if idx == 9 then 100000
  else if idx == 10 then 250000
  else if idx == 11 then 500000
  else if idx == 12 then 1000000
  else if idx == 13 then 2500000
  else if idx == 14 then 5000000
  else 10000000

/-- Maps a latency sample in microseconds to its bucket index in `0..15`. -/
def bucketIndex (latUs : UInt64) : Nat :=
  if latUs <= 100 then 0
  else if latUs <= 250 then 1
  else if latUs <= 500 then 2
  else if latUs <= 1000 then 3
  else if latUs <= 2500 then 4
  else if latUs <= 5000 then 5
  else if latUs <= 10000 then 6
  else if latUs <= 25000 then 7
  else if latUs <= 50000 then 8
  else if latUs <= 100000 then 9
  else if latUs <= 250000 then 10
  else if latUs <= 500000 then 11
  else if latUs <= 1000000 then 12
  else if latUs <= 2500000 then 13
  else if latUs <= 5000000 then 14
  else 15

/-- Fixed-memory 16-bucket microsecond latency histogram. -/
structure LatencyHist where
  buckets : Array Nat
  totalCount : Nat
  sumUs : Nat
  maxUs : UInt64
  deriving Inhabited

def LatencyHist.empty : LatencyHist :=
  { buckets := Array.replicate numLatencyBuckets 0,
    totalCount := 0,
    sumUs := 0,
    maxUs := 0 }

def LatencyHist.count (h : LatencyHist) : Nat :=
  h.totalCount

/-- Records one latency observation in microseconds into the histogram. -/
def LatencyHist.record (h : LatencyHist) (latUs : UInt64) : LatencyHist :=
  let idx := bucketIndex latUs
  let curBuckets := if h.buckets.size == numLatencyBuckets then h.buckets else Array.replicate numLatencyBuckets 0
  let updated := curBuckets.set! idx (curBuckets[idx]! + 1)
  { buckets := updated,
    totalCount := h.totalCount + 1,
    sumUs := h.sumUs + latUs.toNat,
    maxUs := if latUs > h.maxUs then latUs else h.maxUs }

/-- Sums counts across all histogram buckets. -/
def LatencyHist.bucketSum (h : LatencyHist) : Nat := Id.run do
  let mut s : Nat := 0
  for i in [0:h.buckets.size] do
    s := s + h.buckets[i]!
  return s

/-- Finds the smallest bucket index `i ∈ [0, 15]` whose cumulative count reaches `target`. -/
def findBucketForRank (buckets : Array Nat) (target : Nat) : Nat := Id.run do
  let mut cum : Nat := 0
  let mut chosen : Nat := 15
  let mut found : Bool := false
  for i in [0:numLatencyBuckets] do
    let c := if i < buckets.size then buckets[i]! else 0
    cum := cum + c
    if !found && cum >= target then
      chosen := i
      found := true
  return chosen

/-- Returns the upper-bound estimate in microseconds for percentile `pct ∈ [0, 100]`.
Returns `0` on an empty histogram. Monotonically non-decreasing in `pct`. -/
def LatencyHist.percentile (h : LatencyHist) (pct : Nat) : UInt64 :=
  if h.totalCount == 0 then 0
  else
    let p := if pct <= 100 then pct else 100
    let target := (h.totalCount * p + 99) / 100
    bucketBound (findBucketForRank h.buckets target)

def LatencyHist.p50 (h : LatencyHist) : UInt64 := h.percentile 50
def LatencyHist.p95 (h : LatencyHist) : UInt64 := h.percentile 95
def LatencyHist.p99 (h : LatencyHist) : UInt64 := h.percentile 99

-- ============================================================================
-- 5. Shadow Parity Accounting & Session Tracker (`ShadowStats`, `ShadowSession`)
-- ============================================================================

/-- Aggregate or per-method shadow comparison statistics. -/
structure ShadowStats where
  total : Nat
  exactMatch : Nat
  normalizedMatch : Nat
  statusMismatch : Nat
  bodyDivergence : Nat
  primaryErrors : Nat
  referenceErrors : Nat
  primaryLatency : LatencyHist
  referenceLatency : LatencyHist
  deriving Inhabited

def ShadowStats.empty : ShadowStats :=
  { total := 0,
    exactMatch := 0,
    normalizedMatch := 0,
    statusMismatch := 0,
    bodyDivergence := 0,
    primaryErrors := 0,
    referenceErrors := 0,
    primaryLatency := LatencyHist.empty,
    referenceLatency := LatencyHist.empty }

def ShadowStats.diverged (s : ShadowStats) : Nat :=
  s.statusMismatch + s.bodyDivergence

def ShadowStats.matched (s : ShadowStats) : Nat :=
  s.exactMatch + s.normalizedMatch

/-- Records one shadow comparison outcome and both latencies into `ShadowStats`.
Strictly preserves `total = exactMatch + normalizedMatch + statusMismatch + bodyDivergence + primaryErrors + referenceErrors`. -/
def ShadowStats.recordDiff
    (s : ShadowStats)
    (kind : DiffKind)
    (primaryLatUs refLatUs : UInt64) : ShadowStats :=
  let pHist := s.primaryLatency.record primaryLatUs
  let rHist := s.referenceLatency.record refLatUs
  match kind with
  | .exactMatch =>
    { s with
      total := s.total + 1,
      exactMatch := s.exactMatch + 1,
      primaryLatency := pHist,
      referenceLatency := rHist }
  | .normalizedMatch =>
    { s with
      total := s.total + 1,
      normalizedMatch := s.normalizedMatch + 1,
      primaryLatency := pHist,
      referenceLatency := rHist }
  | .statusMismatch =>
    { s with
      total := s.total + 1,
      statusMismatch := s.statusMismatch + 1,
      primaryLatency := pHist,
      referenceLatency := rHist }
  | .bodyDivergence =>
    { s with
      total := s.total + 1,
      bodyDivergence := s.bodyDivergence + 1,
      primaryLatency := pHist,
      referenceLatency := rHist }
  | .primaryError =>
    { s with
      total := s.total + 1,
      primaryErrors := s.primaryErrors + 1,
      primaryLatency := pHist,
      referenceLatency := rHist }
  | .referenceError =>
    { s with
      total := s.total + 1,
      referenceErrors := s.referenceErrors + 1,
      primaryLatency := pHist,
      referenceLatency := rHist }

/-- Parity score in basis points (`0..10000`).
For `total > 0`, equals `10000` iff `diverged = 0 ∧ primaryErrors = 0`. -/
def ShadowStats.parityBps (s : ShadowStats) : Nat :=
  if s.total == 0 then 0
  else
    let bad := s.diverged + s.primaryErrors
    let good := if bad <= s.total then s.total - bad else 0
    (good * 10000) / s.total

/-- Positive p99 latency regression of `primary` over `reference` in microseconds
(`0` whenever primary is at least as fast as reference). -/
def ShadowStats.p99DeltaUs (s : ShadowStats) : UInt64 :=
  let p := s.primaryLatency.p99
  let r := s.referenceLatency.p99
  if p > r then p - r else 0

/-- Per-method shadow statistics entry. -/
structure MethodShadowEntry where
  method : String
  stats : ShadowStats
  deriving Inhabited

/-- Live shadow session tracking aggregate stats, per-method breakdown, and capped diff samples. -/
structure ShadowSession where
  cfg : NormalizeConfig
  aggregate : ShadowStats
  methods : Array MethodShadowEntry
  recentDiffs : Array DiffDiagnostic
  maxDiffSamples : Nat
  deriving Inhabited

def ShadowSession.init (cfg : NormalizeConfig) (maxDiffSamples : Nat) : ShadowSession :=
  { cfg := cfg,
    aggregate := ShadowStats.empty,
    methods := #[],
    recentDiffs := #[],
    maxDiffSamples := maxDiffSamples }

def ShadowSession.getMethodStats (sess : ShadowSession) (method : String) : Option ShadowStats := Id.run do
  let mut res : Option ShadowStats := none
  for i in [0:sess.methods.size] do
    let e := sess.methods[i]!
    if res.isNone && e.method == method then
      res := some e.stats
  return res

/-- Compares a live `(primary, reference)` response pair, updating aggregate stats,
per-method stats, latency histograms, and capped diagnostic samples. -/
def ShadowSession.recordPair
    (sess : ShadowSession)
    (primary reference : RpcResponse) : ShadowSession × DiffDiagnostic := Id.run do
  let diag := compareResponses sess.cfg primary reference
  let agg' := sess.aggregate.recordDiff diag.kind primary.latencyUs reference.latencyUs
  let methodName := primary.method
  let mut found : Bool := false
  let mut updatedMethods : Array MethodShadowEntry := Array.emptyWithCapacity (sess.methods.size + 1)
  for i in [0:sess.methods.size] do
    let e := sess.methods[i]!
    if !found && e.method == methodName then
      found := true
      updatedMethods := updatedMethods.push ⟨e.method, e.stats.recordDiff diag.kind primary.latencyUs reference.latencyUs⟩
    else
      updatedMethods := updatedMethods.push e
  if !found then
    let fresh := ShadowStats.empty.recordDiff diag.kind primary.latencyUs reference.latencyUs
    updatedMethods := updatedMethods.push ⟨methodName, fresh⟩
  let diffs' :=
    if !diag.kind.isMatch && sess.recentDiffs.size < sess.maxDiffSamples then
      sess.recentDiffs.push diag
    else
      sess.recentDiffs
  return ({ sess with aggregate := agg', methods := updatedMethods, recentDiffs := diffs' }, diag)

-- ============================================================================
-- 6. Cutover Gate Evaluator (`CutoverPolicy`, `CutoverVerdict`, `evaluateCutover`)
-- ============================================================================

/-- Production cutover acceptance criteria (`lean-sui` replacing `sui-node`). -/
structure CutoverPolicy where
  minSamples : Nat
  maxPrimaryErrors : Nat
  maxP99RegressionUs : UInt64
  minParityBps : Nat
  deriving Inhabited

def CutoverPolicy.default : CutoverPolicy :=
  { minSamples := 1000,
    maxPrimaryErrors := 0,
    maxP99RegressionUs := 50000,
    minParityBps := 10000 }

/-- Cutover gate verdict. -/
inductive CutoverVerdict where
  | ready
  | insufficientSamples
  | divergenceDetected
  | tooManyPrimaryErrors
  | p99LatencyRegression
  | parityBelowThreshold
  deriving Inhabited

def CutoverVerdict.toNat (v : CutoverVerdict) : Nat :=
  match v with
  | .ready => 0
  | .insufficientSamples => 1
  | .divergenceDetected => 2
  | .tooManyPrimaryErrors => 3
  | .p99LatencyRegression => 4
  | .parityBelowThreshold => 5

def CutoverVerdict.eq (a b : CutoverVerdict) : Bool :=
  a.toNat == b.toNat

def CutoverVerdict.name (v : CutoverVerdict) : String :=
  match v with
  | .ready => "ready"
  | .insufficientSamples => "insufficient_samples"
  | .divergenceDetected => "divergence_detected"
  | .tooManyPrimaryErrors => "too_many_primary_errors"
  | .p99LatencyRegression => "p99_latency_regression"
  | .parityBelowThreshold => "parity_below_threshold"

def CutoverVerdict.isReady (v : CutoverVerdict) : Bool :=
  match v with
  | .ready => true
  | _ => false

/-- Evaluates whether shadow traffic evidence certifies cutover readiness.
Returns `.ready` ONLY IF:
* `stats.total ≥ policy.minSamples`
* `stats.diverged == 0`
* `stats.primaryErrors ≤ policy.maxPrimaryErrors`
* `stats.p99DeltaUs ≤ policy.maxP99RegressionUs`
* `stats.parityBps ≥ policy.minParityBps` -/
def evaluateCutover (policy : CutoverPolicy) (stats : ShadowStats) : CutoverVerdict :=
  if stats.total < policy.minSamples then
    .insufficientSamples
  else if stats.diverged > 0 then
    .divergenceDetected
  else if stats.primaryErrors > policy.maxPrimaryErrors then
    .tooManyPrimaryErrors
  else if stats.p99DeltaUs > policy.maxP99RegressionUs then
    .p99LatencyRegression
  else if stats.parityBps < policy.minParityBps then
    .parityBelowThreshold
  else
    .ready

end Sui.ShadowDiff
