import Fast
import Encoding.Bcs
import Crypto.Blake2b
import Crypto.Ed25519
import Net.Quic
import Net.Http3
import Sui.ObjectVerify
import Sui.Verify

/-!
# Native `zui/1` Proof-Serving Protocol (`Sui.NativeProto`)

Pure-Lean 4 implementation matching `zui/docs/NATIVE-PROTOCOL.md` and `zui/src/serve/native/`
(`proto.zig`, `hello.zig`, `agentpass.zig`, `sub.zig`, `fairq.zig`, `gate.zig`, `dispatch.zig`):

- **Zero-Re-Rendering Raw-BCS Framing:**
  Stream headers use QUIC varints (`Net.Quic`); chain objects, checkpoints, transactions, effects,
  and events travel verbatim as BCS byte slices inside compact BCS envelopes.
- **`Hello` Handshake & Identity Pinning:**
  Version `1` protocol/minor negotiation, 32-byte server Ed25519 public key pinning, 64-bit
  capability bitmask, chain ID matching, retained checkpoint range `[lowestSeq, highestSeq]`,
  and max frame size.
- **`AgentPass` Ed25519 Capability Auth & `AuthGate`:**
  Domain-separated BCS payload (`issuer`, `subject`, `scopes`, `issuedAtMs`, `expiresAtMs`,
  `rateLimitRps`, `nonce`) signed with Ed25519 (`Crypto.Ed25519`), strict expiry check
  (`issuedAtMs ≤ nowMs < expiresAtMs`), scope bitmask enforcement (`hasScope`), and per-subject
  token-bucket rate limiting (`AuthGate`).
- **Proof-Carrying Responses (`ProofBundle`):**
  Embeds BCS `CheckpointSummary`, `AuthorityStrongQuorumSignInfo` (BLS aggregate signature),
  `CheckpointContents`, and `TransactionEffects` verifiable directly by light clients via
  `Sui.verifyObject` and `Sui.checkCertificate`.
- **Credit-Based Backpressure Subscriptions (`SubState`, `SubManager`) & `FairQueue`:**
  Explicit saturating/bounded `credits` counter (`tryPush` NEVER emits when `credits = 0`),
  retention-checked resume (`startSeq < lowestRetained` rejected with `NativeError.pruned`),
  and starvation-free weighted round-robin `FairQueue` scheduling.
- **`PairRelay`:**
  End-to-end encrypted wallet-connect channel relay with role-slot claim secrets, absent-peer
  buffering caps (`≤ 64` frames / `≤ 256 KiB`), and relay frame encoding.
-/

namespace Sui.NativeProto

-- ============================================================================
-- Protocol Constants, Capabilities & Method IDs
-- ============================================================================

def protocolAlpn : String := "zui/1"
def protocolVersion : UInt16 := 1
def serverMinor : UInt16 := 1

-- Request flags (NATIVE-PROTOCOL.md §2.1)
def reqFlagVerify : UInt64 := 0x01
def reqFlagZstdOk : UInt64 := 0x02
def reqFlagReadSets : UInt64 := 0x04
def reqFlagsKnownMask : UInt64 := 0x07

-- Response flags (NATIVE-PROTOCOL.md §2.2)
def respFlagZstd : UInt64 := 0x01
def respFlagProof : UInt64 := 0x02

-- Checkpoint / Tx parts bitmask (NATIVE-PROTOCOL.md §4.1)
def partContents : UInt8 := 0x01
def partTx : UInt8 := 0x02
def partEffects : UInt8 := 0x04
def partEvents : UInt8 := 0x08

-- Server capabilities bitmask (NATIVE-PROTOCOL.md §4.1 `HelloResp.features`)
def capVerified : UInt64 := (1 : UInt64) <<< 0
def capZstd : UInt64 := (1 : UInt64) <<< 1
def capIndexes : UInt64 := (1 : UInt64) <<< 2
def capDryRun : UInt64 := (1 : UInt64) <<< 3
def capSubmit : UInt64 := (1 : UInt64) <<< 4
def capSubscriptions : UInt64 := (1 : UInt64) <<< 5
def capPairRelay : UInt64 := (1 : UInt64) <<< 6
def capEpochInfo : UInt64 := (1 : UInt64) <<< 7
def capFilterCheckpoints : UInt64 := (1 : UInt64) <<< 8
def capFilterAddress : UInt64 := (1 : UInt64) <<< 9
def capFilterObjects : UInt64 := (1 : UInt64) <<< 10
def capFilterEventType : UInt64 := (1 : UInt64) <<< 11
def capFilterPackage : UInt64 := (1 : UInt64) <<< 12
def capEdgeFeed : UInt64 := (1 : UInt64) <<< 32
def capReadSets : UInt64 := (1 : UInt64) <<< 33

-- Method IDs (NATIVE-PROTOCOL.md §4 + explicit credit control)
def methodHello : UInt64 := 0x00
def methodGetObject : UInt64 := 0x01
def methodMultiGetObjects : UInt64 := 0x02
def methodGetCheckpoint : UInt64 := 0x03
def methodGetTransaction : UInt64 := 0x04
def methodQueryIndex : UInt64 := 0x06
def methodSimulate : UInt64 := 0x09
def methodSubmitTx : UInt64 := 0x0a
def methodSubscribe : UInt64 := 0x20
def methodGrantCredits : UInt64 := 0x21
def methodPairRelay : UInt64 := 0x30

-- Subscription data-stream frame types (NATIVE-PROTOCOL.md §5.1)
def subFrameCheckpoint : UInt8 := 0x01
def subFrameTxMatch : UInt8 := 0x02
def subFrameObjectChange : UInt8 := 0x03
def subFrameEventMatch : UInt8 := 0x04
def subFrameCheckpointEnd : UInt8 := 0x05
def subFrameHeartbeat : UInt8 := 0x06
def subFrameEnd : UInt8 := 0x07
def subFrameProof : UInt8 := 0x08

-- PairRelay frame types (NATIVE-PROTOCOL.md §4.3)
def relayFrameData : UInt64 := 0x01
def relayFramePeerUp : UInt64 := 0x02
def relayFramePeerDown : UInt64 := 0x03
def relayFrameEnd : UInt64 := 0x04

def relayRoleDapp : UInt8 := 0
def relayRoleWallet : UInt8 := 1
def relayMaxPayloadBytes : Nat := 65536
def relayMaxBufferedFrames : Nat := 64
def relayMaxBufferedBytes : Nat := 262144

def defaultMaxFrameSize : UInt32 := 1048576
def maxBatchObjects : Nat := 1000
def defaultMaxCredits : UInt64 := 1024

-- ============================================================================
-- Canonical BCS Reader / Writer Primitives
-- ============================================================================

def pushU8 (out : ByteArray) (v : UInt8) : ByteArray :=
  out.push v

def readU8 (buf : ByteArray) (pos : Nat) : Option (UInt8 × Nat) :=
  if pos < buf.size then some (buf[pos]!, pos + 1) else none

def pushBool (out : ByteArray) (v : Bool) : ByteArray :=
  out.push (if v then 1 else 0)

def readBool (buf : ByteArray) (pos : Nat) : Option (Bool × Nat) :=
  if pos < buf.size then
    let b := buf[pos]!
    if b == 0 then some (false, pos + 1)
    else if b == 1 then some (true, pos + 1)
    else none
  else none

def pushU16 (out : ByteArray) (v : UInt16) : ByteArray :=
  (out.push v.toUInt8).push (v >>> 8).toUInt8

def readU16 (buf : ByteArray) (pos : Nat) : Option (UInt16 × Nat) :=
  if pos + 2 <= buf.size then
    let v : UInt16 := buf[pos]!.toUInt16 ||| (buf[pos + 1]!.toUInt16 <<< 8)
    some (v, pos + 2)
  else none

def pushU32 (out : ByteArray) (v : UInt32) : ByteArray :=
  (((out.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push (v >>> 24).toUInt8

def readU32 (buf : ByteArray) (pos : Nat) : Option (UInt32 × Nat) :=
  if pos + 4 <= buf.size then
    let v : UInt32 :=
      buf[pos]!.toUInt32 |||
      (buf[pos + 1]!.toUInt32 <<< 8) |||
      (buf[pos + 2]!.toUInt32 <<< 16) |||
      (buf[pos + 3]!.toUInt32 <<< 24)
    some (v, pos + 4)
  else none

def pushU64 (out : ByteArray) (v : UInt64) : ByteArray :=
  (((((((out.push v.toUInt8).push (v >>> 8).toUInt8).push (v >>> 16).toUInt8).push
    (v >>> 24).toUInt8).push (v >>> 32).toUInt8).push (v >>> 40).toUInt8).push
    (v >>> 48).toUInt8).push (v >>> 56).toUInt8

def readU64 (buf : ByteArray) (pos : Nat) : Option (UInt64 × Nat) :=
  if pos + 8 <= buf.size then
    let v : UInt64 :=
      buf[pos]!.toUInt64 |||
      (buf[pos + 1]!.toUInt64 <<< 8) |||
      (buf[pos + 2]!.toUInt64 <<< 16) |||
      (buf[pos + 3]!.toUInt64 <<< 24) |||
      (buf[pos + 4]!.toUInt64 <<< 32) |||
      (buf[pos + 5]!.toUInt64 <<< 40) |||
      (buf[pos + 6]!.toUInt64 <<< 48) |||
      (buf[pos + 7]!.toUInt64 <<< 56)
    some (v, pos + 8)
  else none

/-- Canonical ULEB128 encoder for `u32`-range values (`< 2^32`). -/
def pushUlebAux (out : ByteArray) (x : Nat) (fuel : Nat) : ByteArray :=
  if fuel < 1 then out.push (x % 128).toUInt8
  else if x < 128 then out.push x.toUInt8
  else pushUlebAux (out.push ((x % 128) + 128).toUInt8) (x / 128) (fuel - 1)

def pushUleb (out : ByteArray) (v : Nat) : ByteArray :=
  pushUlebAux out v 4

/-- Canonical ULEB128 decoder for `u32`-range values (rejects non-canonical trailing zeros and `> 2^32 - 1`). -/
def readUlebAux (buf : ByteArray) (pos acc mul : Nat) (fuel : Nat) : Option (Nat × Nat) :=
  if fuel < 1 then none
  else if pos >= buf.size then none
  else
    let b := buf[pos]!
    let digit := (b &&& 0x7f).toNat
    let nextAcc := acc + digit * mul
    if (b &&& 0x80) == 0 then
      if mul > 1 && digit == 0 then none
      else if nextAcc > 0xFFFFFFFF then none
      else some (nextAcc, pos + 1)
    else
      readUlebAux buf (pos + 1) nextAcc (mul * 128) (fuel - 1)

def readUleb (buf : ByteArray) (pos : Nat) : Option (Nat × Nat) :=
  readUlebAux buf pos 0 1 5

/-- Encodes raw BCS `vector<u8>` (ULEB128 length followed by verbatim bytes). -/
def pushBytes (out b : ByteArray) : ByteArray :=
  pushUleb out b.size ++ b

def readBytes (buf : ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  match readUleb buf pos with
  | none => none
  | some (len, p1) =>
    if len > buf.size - p1 then none
    else some (buf.extract p1 (p1 + len), p1 + len)

def pushString (out : ByteArray) (s : String) : ByteArray :=
  pushBytes out s.toUTF8

def readString (buf : ByteArray) (pos : Nat) : Option (String × Nat) :=
  match readBytes buf pos with
  | none => none
  | some (raw, p1) =>
    if Bcs.utf8Valid raw 0 raw.size then
      some (String.fromUTF8! raw, p1)
    else none

def pushFixed32 (out b : ByteArray) : ByteArray :=
  out ++ b

def readFixed32 (buf : ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  if 32 <= buf.size - pos then
    some (buf.extract pos (pos + 32), pos + 32)
  else none

def pushFixed64 (out b : ByteArray) : ByteArray :=
  out ++ b

def readFixed64 (buf : ByteArray) (pos : Nat) : Option (ByteArray × Nat) :=
  if 64 <= buf.size - pos then
    some (buf.extract pos (pos + 64), pos + 64)
  else none

def pushOptU64 (out : ByteArray) (v : Option UInt64) : ByteArray :=
  match v with
  | none => out.push 0
  | some x => pushU64 (out.push 1) x

def readOptU64 (buf : ByteArray) (pos : Nat) : Option (Option UInt64 × Nat) :=
  match readBool buf pos with
  | none => none
  | some (false, p1) => some (none, p1)
  | some (true, p1) =>
    match readU64 buf p1 with
    | none => none
    | some (x, p2) => some (some x, p2)

def pushOptBytes (out : ByteArray) (v : Option ByteArray) : ByteArray :=
  match v with
  | none => out.push 0
  | some b => pushBytes (out.push 1) b

def readOptBytes (buf : ByteArray) (pos : Nat) : Option (Option ByteArray × Nat) :=
  match readBool buf pos with
  | none => none
  | some (false, p1) => some (none, p1)
  | some (true, p1) =>
    match readBytes buf p1 with
    | none => none
    | some (b, p2) => some (some b, p2)

def pushOptString (out : ByteArray) (v : Option String) : ByteArray :=
  match v with
  | none => out.push 0
  | some s => pushString (out.push 1) s

def readOptString (buf : ByteArray) (pos : Nat) : Option (Option String × Nat) :=
  match readBool buf pos with
  | none => none
  | some (false, p1) => some (none, p1)
  | some (true, p1) =>
    match readString buf p1 with
    | none => none
    | some (s, p2) => some (some s, p2)

def pushOptFixed32 (out : ByteArray) (v : Option ByteArray) : ByteArray :=
  match v with
  | none => out.push 0
  | some b => pushFixed32 (out.push 1) b

def readOptFixed32 (buf : ByteArray) (pos : Nat) : Option (Option ByteArray × Nat) :=
  match readBool buf pos with
  | none => none
  | some (false, p1) => some (none, p1)
  | some (true, p1) =>
    match readFixed32 buf p1 with
    | none => none
    | some (b, p2) => some (some b, p2)

def pushVecBytesAux (out : ByteArray) (arr : Array ByteArray) (idx : Nat) (rem : Nat) : ByteArray :=
  if rem < 1 then out
  else if idx >= arr.size then out
  else pushVecBytesAux (pushBytes out arr[idx]!) arr (idx + 1) (rem - 1)

def pushVecBytes (out : ByteArray) (arr : Array ByteArray) : ByteArray :=
  pushVecBytesAux (pushUleb out arr.size) arr 0 arr.size

def readVecBytesAux (buf : ByteArray) (pos : Nat) (acc : Array ByteArray)
    (rem : Nat) : Option (Array ByteArray × Nat) :=
  if rem < 1 then some (acc, pos)
  else
    match readBytes buf pos with
    | none => none
    | some (b, p1) => readVecBytesAux buf p1 (acc.push b) (rem - 1)

def readVecBytes (buf : ByteArray) (pos : Nat) : Option (Array ByteArray × Nat) :=
  match readUleb buf pos with
  | none => none
  | some (n, p1) =>
    if n > buf.size - p1 then none
    else readVecBytesAux buf p1 (Array.emptyWithCapacity n) n

def pushVecFixed32Aux (out : ByteArray) (arr : Array ByteArray) (idx : Nat) (rem : Nat) : ByteArray :=
  if rem < 1 then out
  else if idx >= arr.size then out
  else pushVecFixed32Aux (pushFixed32 out arr[idx]!) arr (idx + 1) (rem - 1)

def pushVecFixed32 (out : ByteArray) (arr : Array ByteArray) : ByteArray :=
  pushVecFixed32Aux (pushUleb out arr.size) arr 0 arr.size

def readVecFixed32Aux (buf : ByteArray) (pos : Nat) (acc : Array ByteArray)
    (rem : Nat) : Option (Array ByteArray × Nat) :=
  if rem < 1 then some (acc, pos)
  else
    match readFixed32 buf pos with
    | none => none
    | some (b, p1) => readVecFixed32Aux buf p1 (acc.push b) (rem - 1)

def readVecFixed32 (buf : ByteArray) (pos : Nat) : Option (Array ByteArray × Nat) :=
  match readUleb buf pos with
  | none => none
  | some (n, p1) =>
    if n > (buf.size - p1) / 32 then none
    else readVecFixed32Aux buf p1 (Array.emptyWithCapacity n) n

-- ============================================================================
-- Native Error Codes `0..17` (NATIVE-PROTOCOL.md §8)
-- ============================================================================

/-- Complete `zui/1` status/error code enum (`0..17`), matching `zui/src/serve/native/proto.zig`. -/
inductive NativeError where
  | ok
  | badRequest
  | unimplemented
  | notFound
  | pruned
  | unavailable
  | rateLimited
  | unauthenticated
  | permissionDenied
  | tooLarge
  | internal
  | lagged
  | txRejected
  | timeout
  | shutdown
  | wrongChain
  | minorUnsupported
  | featureMissing
  deriving Inhabited

def NativeError.toCode (e : NativeError) : UInt32 :=
  match e with
  | .ok => 0
  | .badRequest => 1
  | .unimplemented => 2
  | .notFound => 3
  | .pruned => 4
  | .unavailable => 5
  | .rateLimited => 6
  | .unauthenticated => 7
  | .permissionDenied => 8
  | .tooLarge => 9
  | .internal => 10
  | .lagged => 11
  | .txRejected => 12
  | .timeout => 13
  | .shutdown => 14
  | .wrongChain => 15
  | .minorUnsupported => 16
  | .featureMissing => 17

def NativeError.fromCode (c : UInt32) : Option NativeError :=
  if c == 0 then some .ok
  else if c == 1 then some .badRequest
  else if c == 2 then some .unimplemented
  else if c == 3 then some .notFound
  else if c == 4 then some .pruned
  else if c == 5 then some .unavailable
  else if c == 6 then some .rateLimited
  else if c == 7 then some .unauthenticated
  else if c == 8 then some .permissionDenied
  else if c == 9 then some .tooLarge
  else if c == 10 then some .internal
  else if c == 11 then some .lagged
  else if c == 12 then some .txRejected
  else if c == 13 then some .timeout
  else if c == 14 then some .shutdown
  else if c == 15 then some .wrongChain
  else if c == 16 then some .minorUnsupported
  else if c == 17 then some .featureMissing
  else none

def NativeError.name (e : NativeError) : String :=
  match e with
  | .ok => "OK"
  | .badRequest => "BAD_REQUEST"
  | .unimplemented => "UNIMPLEMENTED"
  | .notFound => "NOT_FOUND"
  | .pruned => "PRUNED"
  | .unavailable => "UNAVAILABLE"
  | .rateLimited => "RATE_LIMITED"
  | .unauthenticated => "UNAUTHENTICATED"
  | .permissionDenied => "PERMISSION_DENIED"
  | .tooLarge => "TOO_LARGE"
  | .internal => "INTERNAL"
  | .lagged => "LAGGED"
  | .txRejected => "TX_REJECTED"
  | .timeout => "TIMEOUT"
  | .shutdown => "SHUTDOWN"
  | .wrongChain => "WRONG_CHAIN"
  | .minorUnsupported => "MINOR_UNSUPPORTED"
  | .featureMissing => "FEATURE_MISSING"

def NativeError.isOk (e : NativeError) : Bool :=
  match e with
  | .ok => true
  | _ => false

def NativeError.eq (a b : NativeError) : Bool :=
  a.toCode == b.toCode

/-- Structured error payload (`ErrorBody`: `code: u32, message: String, detail: bytes`). -/
structure ErrorBody where
  code : NativeError
  message : String
  detail : ByteArray
  deriving Inhabited

def pushErrorBody (out : ByteArray) (eb : ErrorBody) : ByteArray :=
  pushBytes (pushString (pushU32 out eb.code.toCode) eb.message) eb.detail

def readErrorBody (buf : ByteArray) (pos : Nat) : Option (ErrorBody × Nat) :=
  match readU32 buf pos with
  | none => none
  | some (c, p1) =>
    match NativeError.fromCode c with
    | none => none
    | some code =>
      match readString buf p1 with
      | none => none
      | some (msg, p2) =>
        match readBytes buf p2 with
        | none => none
        | some (detail, p3) => some (⟨code, msg, detail⟩, p3)

-- ============================================================================
-- Hello Handshake & Identity Pinning (NATIVE-PROTOCOL.md §3.3, §4.1)
-- ============================================================================

structure ClientHello where
  protocolVersion : UInt16
  minor : UInt16
  clientName : String
  token : Option ByteArray
  expectedChainId : Option ByteArray
  minMinor : UInt16
  requiredCapabilities : UInt64
  deriving Inhabited

structure ServerHello where
  protocolVersion : UInt16
  minor : UInt16
  serverName : String
  serverPubkey : ByteArray
  capabilities : UInt64
  chainId : ByteArray
  lowestSeq : UInt64
  highestSeq : UInt64
  maxFrameSize : UInt32
  authenticated : Bool
  deriving Inhabited

def pushClientHello (out : ByteArray) (h : ClientHello) : ByteArray :=
  let o1 := pushU16 (pushU16 out h.protocolVersion) h.minor
  let o2 := pushOptBytes (pushString o1 h.clientName) h.token
  let o3 := pushOptFixed32 o2 h.expectedChainId
  pushU64 (pushU16 o3 h.minMinor) h.requiredCapabilities

def readClientHello (buf : ByteArray) (pos : Nat) : Option (ClientHello × Nat) :=
  match readU16 buf pos with
  | none => none
  | some (pv, p1) =>
    match readU16 buf p1 with
    | none => none
    | some (mn, p2) =>
      match readString buf p2 with
      | none => none
      | some (cn, p3) =>
        match readOptBytes buf p3 with
        | none => none
        | some (tok, p4) =>
          match readOptFixed32 buf p4 with
          | none => none
          | some (cid, p5) =>
            match readU16 buf p5 with
            | none => none
            | some (mm, p6) =>
              match readU64 buf p6 with
              | none => none
              | some (caps, p7) =>
                some (⟨pv, mn, cn, tok, cid, mm, caps⟩, p7)

def encodeClientHello (h : ClientHello) : ByteArray :=
  pushClientHello ByteArray.empty h

def decodeClientHello (buf : ByteArray) : Option ClientHello :=
  match readClientHello buf 0 with
  | some (h, p) => if p == buf.size then some h else none
  | none => none

def pushServerHello (out : ByteArray) (h : ServerHello) : ByteArray :=
  let o1 := pushU16 (pushU16 out h.protocolVersion) h.minor
  let o2 := pushFixed32 (pushString o1 h.serverName) h.serverPubkey
  let o3 := pushFixed32 (pushU64 o2 h.capabilities) h.chainId
  let o4 := pushU64 (pushU64 o3 h.lowestSeq) h.highestSeq
  pushBool (pushU32 o4 h.maxFrameSize) h.authenticated

def readServerHello (buf : ByteArray) (pos : Nat) : Option (ServerHello × Nat) :=
  match readU16 buf pos with
  | none => none
  | some (pv, p1) =>
    match readU16 buf p1 with
    | none => none
    | some (mn, p2) =>
      match readString buf p2 with
      | none => none
      | some (sn, p3) =>
        match readFixed32 buf p3 with
        | none => none
        | some (pk, p4) =>
          match readU64 buf p4 with
          | none => none
          | some (caps, p5) =>
            match readFixed32 buf p5 with
            | none => none
            | some (cid, p6) =>
              match readU64 buf p6 with
              | none => none
              | some (lo, p7) =>
                match readU64 buf p7 with
                | none => none
                | some (hi, p8) =>
                  match readU32 buf p8 with
                  | none => none
                  | some (mf, p9) =>
                    match readBool buf p9 with
                    | none => none
                    | some (auth, p10) =>
                      some (⟨pv, mn, sn, pk, caps, cid, lo, hi, mf, auth⟩, p10)

def encodeServerHello (h : ServerHello) : ByteArray :=
  pushServerHello ByteArray.empty h

def decodeServerHello (buf : ByteArray) : Option ServerHello :=
  match readServerHello buf 0 with
  | some (h, p) => if p == buf.size then some h else none
  | none => none

/-- Strict handshake validation matching `zui/src/serve/native/hello.zig` order:
version -> server identity sizing -> chain ID -> minor -> required capabilities. -/
def validateHello (req : ClientHello) (srv : ServerHello) : NativeError :=
  if req.protocolVersion != protocolVersion || srv.protocolVersion != protocolVersion then
    .badRequest
  else if srv.serverPubkey.size != 32 || srv.chainId.size != 32 then
    .internal
  else
    let chainMismatch := match req.expectedChainId with
      | none => false
      | some want => want != srv.chainId
    if chainMismatch then
      .wrongChain
    else if req.minMinor > srv.minor then
      .minorUnsupported
    else if (req.requiredCapabilities &&& (~~~srv.capabilities)) != 0 then
      .featureMissing
    else
      .ok

/-- Verifies a pinned 32-byte Ed25519 server identity key against `ServerHello.serverPubkey`. -/
def verifyPinnedServerKey (expectedPubkey : ByteArray) (srv : ServerHello) : Bool :=
  expectedPubkey.size == 32 && srv.serverPubkey == expectedPubkey

-- ============================================================================
-- AgentPass Ed25519 Capability Auth & Token-Bucket Rate-Limit Gate (`AuthGate`)
-- ============================================================================

-- Capability scope bits for `AgentPass`
def scopeRead : UInt64 := (1 : UInt64) <<< 0
def scopeIndex : UInt64 := (1 : UInt64) <<< 1
def scopeSimulate : UInt64 := (1 : UInt64) <<< 2
def scopeSubmit : UInt64 := (1 : UInt64) <<< 3
def scopeSubscribe : UInt64 := (1 : UInt64) <<< 4
def scopeRelay : UInt64 := (1 : UInt64) <<< 5
def scopeAll : UInt64 := 0x3F

/-- Domain separator prepended before Ed25519 signing of every `AgentPassPayload`. -/
def agentPassDomain : ByteArray := "zui/1::AgentPass::v1\x00".toUTF8

/-- Signed capability payload for an `AgentPass`. -/
structure AgentPassPayload where
  issuer : ByteArray       -- 32-byte Ed25519 issuer public key
  subject : ByteArray      -- 32-byte subject key / principal ID
  scopes : UInt64          -- bitmask of authorized scopes
  issuedAtMs : UInt64      -- inclusive start validity timestamp (unix ms)
  expiresAtMs : UInt64     -- exclusive expiry timestamp (unix ms)
  rateLimitRps : UInt32    -- per-subject request rate limit (requests/sec)
  nonce : UInt64           -- unique pass nonce
  deriving Inhabited

/-- Ed25519-signed `AgentPass` capability token. -/
structure AgentPass where
  payload : AgentPassPayload
  signature : ByteArray    -- 64-byte Ed25519 signature over `agentPassSigningMessage payload`
  deriving Inhabited

def pushAgentPassPayload (out : ByteArray) (p : AgentPassPayload) : ByteArray :=
  let o1 := pushFixed32 (pushFixed32 out p.issuer) p.subject
  let o2 := pushU64 (pushU64 (pushU64 o1 p.scopes) p.issuedAtMs) p.expiresAtMs
  pushU64 (pushU32 o2 p.rateLimitRps) p.nonce

def readAgentPassPayload (buf : ByteArray) (pos : Nat) : Option (AgentPassPayload × Nat) :=
  match readFixed32 buf pos with
  | none => none
  | some (iss, p1) =>
    match readFixed32 buf p1 with
    | none => none
    | some (subj, p2) =>
      match readU64 buf p2 with
      | none => none
      | some (sc, p3) =>
        match readU64 buf p3 with
        | none => none
        | some (iat, p4) =>
          match readU64 buf p4 with
          | none => none
          | some (exp, p5) =>
            match readU32 buf p5 with
            | none => none
            | some (rps, p6) =>
              match readU64 buf p6 with
              | none => none
              | some (nc, p7) =>
                some (⟨iss, subj, sc, iat, exp, rps, nc⟩, p7)

def encodeAgentPassPayload (p : AgentPassPayload) : ByteArray :=
  pushAgentPassPayload ByteArray.empty p

def agentPassSigningMessage (p : AgentPassPayload) : ByteArray :=
  agentPassDomain ++ encodeAgentPassPayload p

/-- Signs an `AgentPassPayload` with the issuer's 32-byte Ed25519 seed. -/
def signAgentPass (issuerSeed : ByteArray) (p : AgentPassPayload) : AgentPass :=
  let pk := Ed25519.publicKey issuerSeed
  let payload : AgentPassPayload := { p with issuer := pk }
  let msg := agentPassSigningMessage payload
  let sig := Ed25519.sign issuerSeed pk msg
  ⟨payload, sig⟩

def pushAgentPass (out : ByteArray) (ap : AgentPass) : ByteArray :=
  pushFixed64 (pushAgentPassPayload out ap.payload) ap.signature

def readAgentPass (buf : ByteArray) (pos : Nat) : Option (AgentPass × Nat) :=
  match readAgentPassPayload buf pos with
  | none => none
  | some (p, p1) =>
    match readFixed64 buf p1 with
    | none => none
    | some (sig, p2) => some (⟨p, sig⟩, p2)

def encodeAgentPass (ap : AgentPass) : ByteArray :=
  pushAgentPass ByteArray.empty ap

def decodeAgentPass (buf : ByteArray) : Option AgentPass :=
  match readAgentPass buf 0 with
  | some (ap, p) => if p == buf.size then some ap else none
  | none => none

/-- True iff every bit in `requiredScope` is set in `scopes`. -/
def hasScope (scopes requiredScope : UInt64) : Bool :=
  (scopes &&& requiredScope) == requiredScope

/-- Verification verdict for `verifyAgentPass`. -/
inductive AgentPassResult where
  | ok
  | badIssuerKey
  | badSubjectId
  | untrustedIssuer
  | invalidTimeWindow
  | notYetValid
  | expired
  | missingScope
  | badSignature
  deriving Inhabited

def AgentPassResult.isOk (r : AgentPassResult) : Bool :=
  match r with
  | .ok => true
  | _ => false

def AgentPassResult.toNativeError (r : AgentPassResult) : NativeError :=
  match r with
  | .ok => .ok
  | .missingScope => .permissionDenied
  | _ => .unauthenticated

/-- Verifies an `AgentPass` against `trustedIssuer` (32B Ed25519 pubkey), current time `nowMs`,
and `requiredScope`. Strict guarantees on `.ok`:
1. `issuer.size = 32`, `subject.size = 32`, and `issuer = trustedIssuer`;
2. `issuedAtMs ≤ nowMs < expiresAtMs`;
3. `hasScope scopes requiredScope = true`;
4. `Ed25519.verify issuer signature (agentPassSigningMessage payload) = true`. -/
def verifyAgentPass (trustedIssuer : ByteArray) (pass : AgentPass)
    (nowMs : UInt64) (requiredScope : UInt64) : AgentPassResult :=
  if pass.payload.issuer.size != 32 then .badIssuerKey
  else if pass.payload.subject.size != 32 then .badSubjectId
  else if pass.payload.issuer != trustedIssuer then .untrustedIssuer
  else if pass.payload.expiresAtMs <= pass.payload.issuedAtMs then .invalidTimeWindow
  else if nowMs < pass.payload.issuedAtMs then .notYetValid
  else if nowMs >= pass.payload.expiresAtMs then .expired
  else if !(hasScope pass.payload.scopes requiredScope) then .missingScope
  else if !(Ed25519.verify pass.payload.issuer pass.signature (agentPassSigningMessage pass.payload)) then
    .badSignature
  else .ok

/-- Per-subject millisecond-precision token bucket (`1 request = 1000 milli-tokens`).
With `rateRps` tokens/second, 1 ms refills exactly `rateRps` milli-tokens. -/
structure TokenBucket where
  subject : ByteArray
  tokensMilli : UInt64
  capacityMilli : UInt64
  rateRps : UInt32
  lastRefillMs : UInt64
  deriving Inhabited

def TokenBucket.init (subject : ByteArray) (rateRps : UInt32) (nowMs : UInt64) : TokenBucket :=
  let effRps : UInt32 := if rateRps == 0 then 1 else rateRps
  let capMilli : UInt64 := effRps.toUInt64 * 1000
  ⟨subject, capMilli, capMilli, effRps, nowMs⟩

/-- Refills a bucket up to `capacityMilli` without `UInt64` overflow. -/
def TokenBucket.refill (b : TokenBucket) (nowMs : UInt64) : TokenBucket :=
  if nowMs <= b.lastRefillMs then b
  else
    let elapsed := nowMs - b.lastRefillMs
    let newTokens : UInt64 :=
      if elapsed >= 1000 then b.capacityMilli
      else
        let added := elapsed * b.rateRps.toUInt64
        let room := if b.tokensMilli >= b.capacityMilli then 0 else b.capacityMilli - b.tokensMilli
        if added >= room then b.capacityMilli else b.tokensMilli + added
    { b with tokensMilli := newTokens, lastRefillMs := nowMs }

/-- Attempts to consume 1 request (1000 milli-tokens) from `b` at `nowMs`.
Returns `(allowed, retryAfterMs, updatedBucket)`. -/
def TokenBucket.tryTake (b : TokenBucket) (nowMs : UInt64) : Bool × UInt32 × TokenBucket :=
  let b1 := b.refill nowMs
  if b1.tokensMilli >= 1000 then
    (true, 0, { b1 with tokensMilli := b1.tokensMilli - 1000 })
  else
    let deficit := 1000 - b1.tokensMilli
    let rate : UInt64 := if b1.rateRps == 0 then 1 else b1.rateRps.toUInt64
    let retryMs := (deficit + rate - 1) / rate
    (false, retryMs.toUInt32, b1)

/-- Stateful authentication + per-subject rate-limit gate (`AuthGate`). -/
structure AuthGate where
  trustedIssuer : ByteArray
  buckets : Array TokenBucket
  deriving Inhabited

def AuthGate.init (trustedIssuer : ByteArray) : AuthGate :=
  ⟨trustedIssuer, #[]⟩

def AuthGate.findBucketIdx (g : AuthGate) (subject : ByteArray) : Option Nat := Id.run do
  for i in [0:g.buckets.size] do
    if g.buckets[i]!.subject == subject then
      return some i
  return none

/-- Verifies `pass` and enforces per-subject token-bucket rate limiting at `nowMs`.
Returns `(NativeError, retryAfterMs, updatedGate)`. -/
def AuthGate.admit (g : AuthGate) (pass : AgentPass) (nowMs : UInt64)
    (requiredScope : UInt64) : NativeError × UInt32 × AuthGate :=
  let vr := verifyAgentPass g.trustedIssuer pass nowMs requiredScope
  match vr with
  | .ok =>
    match g.findBucketIdx pass.payload.subject with
    | some idx =>
      let b0 := g.buckets[idx]!
      let (ok, retryMs, b1) := b0.tryTake nowMs
      let g1 := { g with buckets := g.buckets.set! idx b1 }
      if ok then (.ok, 0, g1) else (.rateLimited, retryMs, g1)
    | none =>
      let b0 := TokenBucket.init pass.payload.subject pass.payload.rateLimitRps nowMs
      let (ok, retryMs, b1) := b0.tryTake nowMs
      let g1 := { g with buckets := g.buckets.push b1 }
      if ok then (.ok, 0, g1) else (.rateLimited, retryMs, g1)
  | err => (err.toNativeError, 0, g)

-- ============================================================================
-- Proof-Carrying Responses (`ProofBundle`, integrated with `Sui.ObjectVerify`)
-- ============================================================================

/-- Certified checkpoint bytes (summary BCS + BLS quorum cert BCS + contents BCS). -/
structure ProofCheckpoint where
  summaryBcs : ByteArray
  certBcs : ByteArray
  contentsBcs : ByteArray
  deriving Inhabited

/-- Per-item inclusion proof referencing an index in `ProofBundle.checkpoints`. -/
inductive ItemProof where
  | none
  | tx (checkpointIdx : UInt32) (effectsBcs : ByteArray)
  | object (checkpointIdx : UInt32) (effectsBcs : ByteArray)
  deriving Inhabited

/-- Self-contained proof bundle attached to verified `zui/1` responses (NATIVE-PROTOCOL.md §7). -/
structure ProofBundle where
  checkpoints : Array ProofCheckpoint
  items : Array ItemProof
  deriving Inhabited

def pushProofCheckpoint (out : ByteArray) (cp : ProofCheckpoint) : ByteArray :=
  pushBytes (pushBytes (pushBytes out cp.summaryBcs) cp.certBcs) cp.contentsBcs

def readProofCheckpoint (buf : ByteArray) (pos : Nat) : Option (ProofCheckpoint × Nat) :=
  match readBytes buf pos with
  | none => none
  | some (s, p1) =>
    match readBytes buf p1 with
    | none => none
    | some (c, p2) =>
      match readBytes buf p2 with
      | none => none
      | some (ct, p3) => some (⟨s, c, ct⟩, p3)

def pushItemProof (out : ByteArray) (ip : ItemProof) : ByteArray :=
  match ip with
  | .none => out.push 0
  | .tx idx eff => pushBytes (pushU32 (out.push 1) idx) eff
  | .object idx eff => pushBytes (pushU32 (out.push 2) idx) eff

def readItemProof (buf : ByteArray) (pos : Nat) : Option (ItemProof × Nat) :=
  match readU8 buf pos with
  | none => none
  | some (0, p1) => some (.none, p1)
  | some (1, p1) =>
    match readU32 buf p1 with
    | none => none
    | some (idx, p2) =>
      match readBytes buf p2 with
      | none => none
      | some (eff, p3) => some (.tx idx eff, p3)
  | some (2, p1) =>
    match readU32 buf p1 with
    | none => none
    | some (idx, p2) =>
      match readBytes buf p2 with
      | none => none
      | some (eff, p3) => some (.object idx eff, p3)
  | _ => none

def pushVecProofCpAux (out : ByteArray) (arr : Array ProofCheckpoint) (idx : Nat) (rem : Nat) : ByteArray :=
  if rem < 1 then out
  else if idx >= arr.size then out
  else pushVecProofCpAux (pushProofCheckpoint out arr[idx]!) arr (idx + 1) (rem - 1)

def readVecProofCpAux (buf : ByteArray) (pos : Nat) (acc : Array ProofCheckpoint)
    (rem : Nat) : Option (Array ProofCheckpoint × Nat) :=
  if rem < 1 then some (acc, pos)
  else
    match readProofCheckpoint buf pos with
    | none => none
    | some (cp, p1) => readVecProofCpAux buf p1 (acc.push cp) (rem - 1)

def pushVecItemProofAux (out : ByteArray) (arr : Array ItemProof) (idx : Nat) (rem : Nat) : ByteArray :=
  if rem < 1 then out
  else if idx >= arr.size then out
  else pushVecItemProofAux (pushItemProof out arr[idx]!) arr (idx + 1) (rem - 1)

def readVecItemProofAux (buf : ByteArray) (pos : Nat) (acc : Array ItemProof)
    (rem : Nat) : Option (Array ItemProof × Nat) :=
  if rem < 1 then some (acc, pos)
  else
    match readItemProof buf pos with
    | none => none
    | some (ip, p1) => readVecItemProofAux buf p1 (acc.push ip) (rem - 1)

def pushProofBundle (out : ByteArray) (pb : ProofBundle) : ByteArray :=
  let o1 := pushVecProofCpAux (pushUleb out pb.checkpoints.size) pb.checkpoints 0 pb.checkpoints.size
  pushVecItemProofAux (pushUleb o1 pb.items.size) pb.items 0 pb.items.size

def readProofBundle (buf : ByteArray) (pos : Nat) : Option (ProofBundle × Nat) :=
  match readUleb buf pos with
  | none => none
  | some (ncp, p1) =>
    if ncp > buf.size - p1 then none
    else
      match readVecProofCpAux buf p1 (Array.emptyWithCapacity ncp) ncp with
      | none => none
      | some (cps, p2) =>
        match readUleb buf p2 with
        | none => none
        | some (nit, p3) =>
          if nit > buf.size - p3 then none
          else
            match readVecItemProofAux buf p3 (Array.emptyWithCapacity nit) nit with
            | none => none
            | some (its, p4) => some (⟨cps, its⟩, p4)

def encodeProofBundle (pb : ProofBundle) : ByteArray :=
  pushProofBundle ByteArray.empty pb

def decodeProofBundle (buf : ByteArray) : Option ProofBundle :=
  match readProofBundle buf 0 with
  | some (pb, p) => if p == buf.size then some pb else none
  | none => none

/-- Verifies an object item in `bundle` directly against a `Sui.TrustedCommittee`
using `Sui.verifyObject` (full BLS12-381 quorum + contents digest + effects + object digest chain). -/
def ProofBundle.verifyObjectItem (committee : Sui.TrustedCommittee) (bundle : ProofBundle)
    (itemIdx : Nat) (objectBcs : ByteArray) (expectedObjectId : Option ByteArray)
    (expectedVersion : Option UInt64) : Sui.ObjectVerifyResult :=
  if itemIdx >= bundle.items.size then
    .err (.parseError "proof item index out of range")
  else
    match bundle.items[itemIdx]! with
    | .object cpIdx effectsBcs =>
      if cpIdx.toNat >= bundle.checkpoints.size then
        .err (.parseError "proof checkpoint index out of range")
      else
        let cp := bundle.checkpoints[cpIdx.toNat]!
        Sui.verifyObject committee cp.summaryBcs cp.certBcs cp.contentsBcs effectsBcs
          objectBcs expectedObjectId expectedVersion
    | _ => .err (.parseError "expected object item proof")

/-- Verifies a checkpoint's BLS12-381 quorum certificate & contents digest binding
directly against `Sui.TrustedCommittee`. -/
def ProofCheckpoint.verifyCert (committee : Sui.TrustedCommittee) (cp : ProofCheckpoint) : Sui.Verdict :=
  let cs := Sui.checkpointSummary cp.summaryBcs (Bcs.start 0)
  if cs.err != 0 || cs.pos != cp.summaryBcs.size then .decode
  else
    let cq := Sui.quorumSignInfo cp.certBcs (Bcs.start 0)
    if cq.err != 0 || cq.pos != cp.certBcs.size then .decode
    else
      let sumSpan : Bcs.Span := ⟨0, cp.summaryBcs.size⟩
      let s := Sui.Summary.parse cp.summaryBcs sumSpan
      if !s.ok then .decode
      else if s.epoch != committee.epoch then .epochMismatch
      else
        let certBuf := cp.summaryBcs ++ cp.certBcs
        let cv := Sui.checkCertificate committee.prepared certBuf sumSpan ⟨cp.summaryBcs.size, cp.certBcs.size⟩
        if !cv.isOk then cv
        else
          let actualCd := Sui.contentsDigest cp.contentsBcs ⟨0, cp.contentsBcs.size⟩
          if !(Sui.digestAt cp.summaryBcs s.contentDigest actualCd) then
            .digestMismatch .contents 0
          else .ok

-- ============================================================================
-- Zero-Re-Rendering Raw-BCS Request / Response Envelope (`NativeReq`, `NativeResp`)
-- ============================================================================

structure ObjectKey where
  id : ByteArray
  version : Option UInt64
  deriving Inhabited

def pushObjectKey (out : ByteArray) (k : ObjectKey) : ByteArray :=
  pushOptU64 (pushFixed32 out k.id) k.version

def readObjectKey (buf : ByteArray) (pos : Nat) : Option (ObjectKey × Nat) :=
  match readFixed32 buf pos with
  | none => none
  | some (id, p1) =>
    match readOptU64 buf p1 with
    | none => none
    | some (ver, p2) => some (⟨id, ver⟩, p2)

def pushVecObjectKeyAux (out : ByteArray) (arr : Array ObjectKey) (idx : Nat) (rem : Nat) : ByteArray :=
  if rem < 1 then out
  else if idx >= arr.size then out
  else pushVecObjectKeyAux (pushObjectKey out arr[idx]!) arr (idx + 1) (rem - 1)

def readVecObjectKeyAux (buf : ByteArray) (pos : Nat) (acc : Array ObjectKey)
    (rem : Nat) : Option (Array ObjectKey × Nat) :=
  if rem < 1 then some (acc, pos)
  else
    match readObjectKey buf pos with
    | none => none
    | some (k, p1) => readVecObjectKeyAux buf p1 (acc.push k) (rem - 1)

inductive ObjectResult where
  | found (version : UInt64) (digest : ByteArray) (objectBcs : ByteArray)
  | notFound
  | deleted (version : UInt64) (kind : UInt8)
  | versionNotFound
  deriving Inhabited

def pushObjectResult (out : ByteArray) (r : ObjectResult) : ByteArray :=
  match r with
  | .found ver dig obj => pushBytes (pushFixed32 (pushU64 (out.push 0) ver) dig) obj
  | .notFound => out.push 1
  | .deleted ver kind => pushU8 (pushU64 (out.push 2) ver) kind
  | .versionNotFound => out.push 3

def readObjectResult (buf : ByteArray) (pos : Nat) : Option (ObjectResult × Nat) :=
  match readU8 buf pos with
  | none => none
  | some (0, p1) =>
    match readU64 buf p1 with
    | none => none
    | some (ver, p2) =>
      match readFixed32 buf p2 with
      | none => none
      | some (dig, p3) =>
        match readBytes buf p3 with
        | none => none
        | some (obj, p4) => some (.found ver dig obj, p4)
  | some (1, p1) => some (.notFound, p1)
  | some (2, p1) =>
    match readU64 buf p1 with
    | none => none
    | some (ver, p2) =>
      match readU8 buf p2 with
      | none => none
      | some (kind, p3) => some (.deleted ver kind, p3)
  | some (3, p1) => some (.versionNotFound, p1)
  | _ => none

def pushVecObjectResultAux (out : ByteArray) (arr : Array ObjectResult) (idx : Nat) (rem : Nat) : ByteArray :=
  if rem < 1 then out
  else if idx >= arr.size then out
  else pushVecObjectResultAux (pushObjectResult out arr[idx]!) arr (idx + 1) (rem - 1)

def readVecObjectResultAux (buf : ByteArray) (pos : Nat) (acc : Array ObjectResult)
    (rem : Nat) : Option (Array ObjectResult × Nat) :=
  if rem < 1 then some (acc, pos)
  else
    match readObjectResult buf pos with
    | none => none
    | some (r, p1) => readVecObjectResultAux buf p1 (acc.push r) (rem - 1)

/-- Server-side subscription filter (NATIVE-PROTOCOL.md §5). -/
inductive SubFilter where
  | checkpoints
  | address (addr : ByteArray) (roles : UInt8)
  | objects (ids : Array ByteArray)
  | eventType (typePrefix : String)
  | package (pkgId : ByteArray)
  deriving Inhabited

def pushSubFilter (out : ByteArray) (f : SubFilter) : ByteArray :=
  match f with
  | .checkpoints => out.push 0
  | .address addr roles => pushU8 (pushFixed32 (out.push 1) addr) roles
  | .objects ids => pushVecFixed32 (out.push 2) ids
  | .eventType pfx => pushString (out.push 3) pfx
  | .package pkgId => pushFixed32 (out.push 4) pkgId

def readSubFilter (buf : ByteArray) (pos : Nat) : Option (SubFilter × Nat) :=
  match readU8 buf pos with
  | none => none
  | some (0, p1) => some (.checkpoints, p1)
  | some (1, p1) =>
    match readFixed32 buf p1 with
    | none => none
    | some (addr, p2) =>
      match readU8 buf p2 with
      | none => none
      | some (roles, p3) => some (.address addr roles, p3)
  | some (2, p1) =>
    match readVecFixed32 buf p1 with
    | none => none
    | some (ids, p2) =>
      if ids.size > 1024 then none else some (.objects ids, p2)
  | some (3, p1) =>
    match readString buf p1 with
    | none => none
    | some (pfx, p2) => some (.eventType pfx, p2)
  | some (4, p1) =>
    match readFixed32 buf p1 with
    | none => none
    | some (pkg, p2) => some (.package pkg, p2)
  | _ => none

/-- All core `zui/1` native RPC & control requests. -/
inductive NativeReq where
  | hello (req : ClientHello)
  | getObject (id : ByteArray) (version : Option UInt64) (withProof : Bool)
  | multiGetObjects (keys : Array ObjectKey) (withProof : Bool)
  | getCheckpoint (seq : Option UInt64) (parts : UInt8) (withProof : Bool)
  | getTransaction (digest : ByteArray) (parts : UInt8) (withProof : Bool)
  | queryIndex (owner : ByteArray) (typeFilter : Option String) (cursor : Option ByteArray) (limit : UInt32)
  | simulate (txDataBcs : ByteArray) (flags : UInt8)
  | submitTx (txDataBcs : ByteArray) (signatures : Array ByteArray) (waitMode : UInt8)
  | subscribe (filter : SubFilter) (startSeq : Option UInt64) (parts : UInt8) (initialCredits : UInt64) (withProof : Bool)
  | grantCredits (subId : UInt64) (delta : UInt64)
  | pairRelay (sessionId : ByteArray) (role : UInt8) (claim : ByteArray) (payload : ByteArray)
  deriving Inhabited

def NativeReq.methodId (r : NativeReq) : UInt64 :=
  match r with
  | .hello _ => methodHello
  | .getObject _ _ _ => methodGetObject
  | .multiGetObjects _ _ => methodMultiGetObjects
  | .getCheckpoint _ _ _ => methodGetCheckpoint
  | .getTransaction _ _ _ => methodGetTransaction
  | .queryIndex _ _ _ _ => methodQueryIndex
  | .simulate _ _ => methodSimulate
  | .submitTx _ _ _ => methodSubmitTx
  | .subscribe _ _ _ _ _ => methodSubscribe
  | .grantCredits _ _ => methodGrantCredits
  | .pairRelay _ _ _ _ => methodPairRelay

def NativeReq.wireFlags (r : NativeReq) : UInt64 :=
  match r with
  | .getObject _ _ true => reqFlagVerify
  | .multiGetObjects _ true => reqFlagVerify
  | .getCheckpoint _ _ true => reqFlagVerify
  | .getTransaction _ _ true => reqFlagVerify
  | .subscribe _ _ _ _ true => reqFlagVerify
  | _ => 0

def NativeReq.requiredScope (r : NativeReq) : UInt64 :=
  match r with
  | .hello _ => 0
  | .getObject _ _ _ => scopeRead
  | .multiGetObjects _ _ => scopeRead
  | .getCheckpoint _ _ _ => scopeRead
  | .getTransaction _ _ _ => scopeRead
  | .queryIndex _ _ _ _ => scopeIndex
  | .simulate _ _ => scopeSimulate
  | .submitTx _ _ _ => scopeSubmit
  | .subscribe _ _ _ _ _ => scopeSubscribe
  | .grantCredits _ _ => scopeSubscribe
  | .pairRelay _ _ _ _ => scopeRelay

def encodeNativeReqBody (r : NativeReq) : ByteArray :=
  match r with
  | .hello h => pushClientHello ByteArray.empty h
  | .getObject id ver _ => pushOptU64 (pushFixed32 ByteArray.empty id) ver
  | .multiGetObjects keys _ =>
    pushVecObjectKeyAux (pushUleb ByteArray.empty keys.size) keys 0 keys.size
  | .getCheckpoint seq parts _ =>
    pushU8 (pushOptU64 ByteArray.empty seq) parts
  | .getTransaction digest parts _ =>
    pushU8 (pushFixed32 ByteArray.empty digest) parts
  | .queryIndex owner tf cur lim =>
    pushU32 (pushOptBytes (pushOptString (pushFixed32 ByteArray.empty owner) tf) cur) lim
  | .simulate txData flags =>
    pushU8 (pushBytes ByteArray.empty txData) flags
  | .submitTx txData sigs waitMode =>
    pushU8 (pushVecBytes (pushBytes ByteArray.empty txData) sigs) waitMode
  | .subscribe flt startSeq parts initCred _ =>
    pushU64 (pushU8 (pushOptU64 (pushSubFilter ByteArray.empty flt) startSeq) parts) initCred
  | .grantCredits subId delta =>
    pushU64 (pushU64 ByteArray.empty subId) delta
  | .pairRelay sid role claim payload =>
    pushBytes (pushFixed32 (pushU8 (pushFixed32 ByteArray.empty sid) role) claim) payload

/-- Encodes a `NativeReq` into raw `zui/1` wire bytes:
`varint(methodId) || varint(flags) || BCS(body)`. -/
def encodeNativeReq (r : NativeReq) : ByteArray :=
  let hdr := Quic.pushVarint (Quic.pushVarint ByteArray.empty r.methodId) r.wireFlags
  hdr ++ encodeNativeReqBody r

/-- Decodes a `NativeReq` from `zui/1` wire bytes, rejecting unknown methods,
unknown flag bits, truncated bodies, and trailing bytes. -/
def decodeNativeReq (buf : ByteArray) : Option NativeReq :=
  let rMethod := Quic.readVarint buf 0
  if !rMethod.ok then none
  else
    let rFlags := Quic.readVarint buf rMethod.nextPos
    if !rFlags.ok then none
    else if (rFlags.val &&& (~~~reqFlagsKnownMask)) != 0 then none
    else
      let withProof := (rFlags.val &&& reqFlagVerify) != 0
      let p := rFlags.nextPos
      if rMethod.val == methodHello then
        match readClientHello buf p with
        | some (h, pEnd) => if pEnd == buf.size then some (.hello h) else none
        | none => none
      else if rMethod.val == methodGetObject then
        match readFixed32 buf p with
        | none => none
        | some (id, p1) =>
          match readOptU64 buf p1 with
          | some (ver, pEnd) => if pEnd == buf.size then some (.getObject id ver withProof) else none
          | none => none
      else if rMethod.val == methodMultiGetObjects then
        match readUleb buf p with
        | none => none
        | some (n, p1) =>
          if n > maxBatchObjects || n > (buf.size - p1) / 33 then none
          else
            match readVecObjectKeyAux buf p1 (Array.emptyWithCapacity n) n with
            | some (keys, pEnd) => if pEnd == buf.size then some (.multiGetObjects keys withProof) else none
            | none => none
      else if rMethod.val == methodGetCheckpoint then
        match readOptU64 buf p with
        | none => none
        | some (seq, p1) =>
          match readU8 buf p1 with
          | some (parts, pEnd) => if pEnd == buf.size then some (.getCheckpoint seq parts withProof) else none
          | none => none
      else if rMethod.val == methodGetTransaction then
        match readFixed32 buf p with
        | none => none
        | some (dig, p1) =>
          match readU8 buf p1 with
          | some (parts, pEnd) => if pEnd == buf.size then some (.getTransaction dig parts withProof) else none
          | none => none
      else if rMethod.val == methodQueryIndex then
        match readFixed32 buf p with
        | none => none
        | some (owner, p1) =>
          match readOptString buf p1 with
          | none => none
          | some (tf, p2) =>
            match readOptBytes buf p2 with
            | none => none
            | some (cur, p3) =>
              match readU32 buf p3 with
              | some (lim, pEnd) => if pEnd == buf.size then some (.queryIndex owner tf cur lim) else none
              | none => none
      else if rMethod.val == methodSimulate then
        match readBytes buf p with
        | none => none
        | some (tx, p1) =>
          match readU8 buf p1 with
          | some (fl, pEnd) => if pEnd == buf.size then some (.simulate tx fl) else none
          | none => none
      else if rMethod.val == methodSubmitTx then
        match readBytes buf p with
        | none => none
        | some (tx, p1) =>
          match readVecBytes buf p1 with
          | none => none
          | some (sigs, p2) =>
            match readU8 buf p2 with
            | some (wm, pEnd) => if pEnd == buf.size then some (.submitTx tx sigs wm) else none
            | none => none
      else if rMethod.val == methodSubscribe then
        match readSubFilter buf p with
        | none => none
        | some (flt, p1) =>
          match readOptU64 buf p1 with
          | none => none
          | some (ss, p2) =>
            match readU8 buf p2 with
            | none => none
            | some (parts, p3) =>
              match readU64 buf p3 with
              | some (cred, pEnd) =>
                if pEnd == buf.size then some (.subscribe flt ss parts cred withProof) else none
              | none => none
      else if rMethod.val == methodGrantCredits then
        match readU64 buf p with
        | none => none
        | some (sid, p1) =>
          match readU64 buf p1 with
          | some (delta, pEnd) => if pEnd == buf.size then some (.grantCredits sid delta) else none
          | none => none
      else if rMethod.val == methodPairRelay then
        match readFixed32 buf p with
        | none => none
        | some (sid, p1) =>
          match readU8 buf p1 with
          | none => none
          | some (role, p2) =>
            match readFixed32 buf p2 with
            | none => none
            | some (claim, p3) =>
              match readBytes buf p3 with
              | some (payload, pEnd) =>
                if pEnd == buf.size then some (.pairRelay sid role claim payload) else none
              | none => none
      else none

/-- All `zui/1` native RPC & control responses (including proof-carrying responses and errors). -/
inductive NativeResp where
  | hello (resp : ServerHello)
  | object (result : ObjectResult) (proof : Option ProofBundle)
  | objects (results : Array ObjectResult) (proof : Option ProofBundle)
  | checkpoint (seq : UInt64) (summaryBcs : ByteArray) (contentsBcs : Option ByteArray) (txsBcs : Array ByteArray) (proof : Option ProofBundle)
  | transaction (digest : ByteArray) (checkpointSeq : UInt64) (txBcs : Option ByteArray) (effectsBcs : Option ByteArray) (eventsBcs : Option ByteArray) (proof : Option ProofBundle)
  | indexPage (objects : Array ObjectResult) (nextCursor : Option ByteArray) (asOfSeq : UInt64)
  | simulateResult (effectsBcs : ByteArray) (eventsBcs : Option ByteArray) (outputObjectsBcs : Array ByteArray) (execError : Option String)
  | submitResult (digest : ByteArray) (effectsBcs : Option ByteArray) (checkpointSeq : Option UInt64)
  | subscribeAck (subId : UInt64) (startSeq : UInt64) (lowestAvailable : UInt64)
  | creditsAck (subId : UInt64) (remainingCredits : UInt64)
  | pairRelayAck (sessionId : ByteArray) (peerPresent : Bool) (payload : ByteArray)
  | err (body : ErrorBody)
  deriving Inhabited

/-- Distinct response variant tag (`0..11`). -/
def NativeResp.tag (r : NativeResp) : UInt8 :=
  match r with
  | .hello _ => 0
  | .object _ _ => 1
  | .objects _ _ => 2
  | .checkpoint _ _ _ _ _ => 3
  | .transaction _ _ _ _ _ _ => 4
  | .indexPage _ _ _ => 5
  | .simulateResult _ _ _ _ => 6
  | .submitResult _ _ _ => 7
  | .subscribeAck _ _ _ => 8
  | .creditsAck _ _ => 9
  | .pairRelayAck _ _ _ => 10
  | .err _ => 11

def NativeResp.proofOpt (r : NativeResp) : Option ProofBundle :=
  match r with
  | .object _ p => p
  | .objects _ p => p
  | .checkpoint _ _ _ _ p => p
  | .transaction _ _ _ _ _ p => p
  | _ => none

def NativeResp.wireFlags (r : NativeResp) : UInt64 :=
  match r.proofOpt with
  | some _ => respFlagProof
  | none => 0

def encodeNativeRespOkBody (r : NativeResp) : ByteArray :=
  match r with
  | .hello h => pushServerHello ByteArray.empty h
  | .object res _ => pushObjectResult ByteArray.empty res
  | .objects rs _ => pushVecObjectResultAux (pushUleb ByteArray.empty rs.size) rs 0 rs.size
  | .checkpoint seq sum ct txs _ =>
    pushVecBytes (pushOptBytes (pushBytes (pushU64 ByteArray.empty seq) sum) ct) txs
  | .transaction dig cpSeq tx eff ev _ =>
    pushOptBytes (pushOptBytes (pushOptBytes (pushU64 (pushFixed32 ByteArray.empty dig) cpSeq) tx) eff) ev
  | .indexPage objs cur asOf =>
    pushU64 (pushOptBytes (pushVecObjectResultAux (pushUleb ByteArray.empty objs.size) objs 0 objs.size) cur) asOf
  | .simulateResult eff ev objs execErr =>
    pushOptString (pushVecBytes (pushOptBytes (pushBytes ByteArray.empty eff) ev) objs) execErr
  | .submitResult dig eff cpSeq =>
    pushOptU64 (pushOptBytes (pushFixed32 ByteArray.empty dig) eff) cpSeq
  | .subscribeAck sid st lo =>
    pushU64 (pushU64 (pushU64 ByteArray.empty sid) st) lo
  | .creditsAck sid rem =>
    pushU64 (pushU64 ByteArray.empty sid) rem
  | .pairRelayAck sid peer pl =>
    pushBytes (pushBool (pushFixed32 ByteArray.empty sid) peer) pl
  | .err _ => ByteArray.empty

/-- Encodes a `NativeResp` into `zui/1` wire bytes:
- OK: `0x00 || varint(flags) || u8(respTag) || BCS(body) || [BCS(proof)]`
- Error: `u8(code) || varint(0) || BCS(ErrorBody)`. -/
def encodeNativeResp (r : NativeResp) : ByteArray :=
  match r with
  | .err eb =>
    let statusByte : UInt8 := if eb.code.toCode == 0 then 1 else eb.code.toCode.toUInt8
    let hdr := Quic.pushVarint ((ByteArray.emptyWithCapacity 32).push statusByte) 0
    pushErrorBody hdr eb
  | _ =>
    let hdr := (Quic.pushVarint ((ByteArray.emptyWithCapacity 32).push 0) r.wireFlags).push r.tag
    let withBody := hdr ++ encodeNativeRespOkBody r
    match r.proofOpt with
    | some pb => pushProofBundle withBody pb
    | none => withBody

def readOptionalProof (buf : ByteArray) (pos : Nat) (hasProof : Bool) :
    Option (Option ProofBundle × Nat) :=
  if !hasProof then some (none, pos)
  else
    match readProofBundle buf pos with
    | none => none
    | some (pb, p1) => some (some pb, p1)

/-- Decodes a `NativeResp` from `zui/1` wire bytes, strictly checking status, flags, tag,
trailing proof bundle, and exact end-of-buffer consumption. -/
def decodeNativeResp (buf : ByteArray) : Option NativeResp :=
  if buf.size < 2 then none
  else
    let status := buf[0]!
    let rFlags := Quic.readVarint buf 1
    if !rFlags.ok then none
    else if status != 0 then
      if rFlags.val != 0 then none
      else
        match readErrorBody buf rFlags.nextPos with
        | some (eb, pEnd) =>
          if pEnd == buf.size && eb.code.toCode.toUInt8 == status then some (.err eb) else none
        | none => none
    else
      let hasProof := (rFlags.val &&& respFlagProof) != 0
      if (rFlags.val &&& (~~~respFlagProof)) != 0 then none
      else
        match readU8 buf rFlags.nextPos with
        | none => none
        | some (tag, p) =>
          if tag == 0 then
            if hasProof then none
            else
              match readServerHello buf p with
              | some (h, pEnd) => if pEnd == buf.size then some (.hello h) else none
              | none => none
          else if tag == 1 then
            match readObjectResult buf p with
            | none => none
            | some (res, p1) =>
              match readOptionalProof buf p1 hasProof with
              | some (pr, pEnd) => if pEnd == buf.size then some (.object res pr) else none
              | none => none
          else if tag == 2 then
            match readUleb buf p with
            | none => none
            | some (n, p1) =>
              if n > buf.size - p1 then none
              else
                match readVecObjectResultAux buf p1 (Array.emptyWithCapacity n) n with
                | none => none
                | some (rs, p2) =>
                  match readOptionalProof buf p2 hasProof with
                  | some (pr, pEnd) => if pEnd == buf.size then some (.objects rs pr) else none
                  | none => none
          else if tag == 3 then
            match readU64 buf p with
            | none => none
            | some (seq, p1) =>
              match readBytes buf p1 with
              | none => none
              | some (sum, p2) =>
                match readOptBytes buf p2 with
                | none => none
                | some (ct, p3) =>
                  match readVecBytes buf p3 with
                  | none => none
                  | some (txs, p4) =>
                    match readOptionalProof buf p4 hasProof with
                    | some (pr, pEnd) =>
                      if pEnd == buf.size then some (.checkpoint seq sum ct txs pr) else none
                    | none => none
          else if tag == 4 then
            match readFixed32 buf p with
            | none => none
            | some (dig, p1) =>
              match readU64 buf p1 with
              | none => none
              | some (cpSeq, p2) =>
                match readOptBytes buf p2 with
                | none => none
                | some (tx, p3) =>
                  match readOptBytes buf p3 with
                  | none => none
                  | some (eff, p4) =>
                    match readOptBytes buf p4 with
                    | none => none
                    | some (ev, p5) =>
                      match readOptionalProof buf p5 hasProof with
                      | some (pr, pEnd) =>
                        if pEnd == buf.size then some (.transaction dig cpSeq tx eff ev pr) else none
                      | none => none
          else if tag == 5 then
            if hasProof then none
            else
              match readUleb buf p with
              | none => none
              | some (n, p1) =>
                if n > buf.size - p1 then none
                else
                  match readVecObjectResultAux buf p1 (Array.emptyWithCapacity n) n with
                  | none => none
                  | some (objs, p2) =>
                    match readOptBytes buf p2 with
                    | none => none
                    | some (cur, p3) =>
                      match readU64 buf p3 with
                      | some (asOf, pEnd) =>
                        if pEnd == buf.size then some (.indexPage objs cur asOf) else none
                      | none => none
          else if tag == 6 then
            if hasProof then none
            else
              match readBytes buf p with
              | none => none
              | some (eff, p1) =>
                match readOptBytes buf p1 with
                | none => none
                | some (ev, p2) =>
                  match readVecBytes buf p2 with
                  | none => none
                  | some (objs, p3) =>
                    match readOptString buf p3 with
                    | some (ee, pEnd) =>
                      if pEnd == buf.size then some (.simulateResult eff ev objs ee) else none
                    | none => none
          else if tag == 7 then
            if hasProof then none
            else
              match readFixed32 buf p with
              | none => none
              | some (dig, p1) =>
                match readOptBytes buf p1 with
                | none => none
                | some (eff, p2) =>
                  match readOptU64 buf p2 with
                  | some (cpSeq, pEnd) =>
                    if pEnd == buf.size then some (.submitResult dig eff cpSeq) else none
                  | none => none
          else if tag == 8 then
            if hasProof then none
            else
              match readU64 buf p with
              | none => none
              | some (sid, p1) =>
                match readU64 buf p1 with
                | none => none
                | some (st, p2) =>
                  match readU64 buf p2 with
                  | some (lo, pEnd) =>
                    if pEnd == buf.size then some (.subscribeAck sid st lo) else none
                  | none => none
          else if tag == 9 then
            if hasProof then none
            else
              match readU64 buf p with
              | none => none
              | some (sid, p1) =>
                match readU64 buf p1 with
                | some (rem, pEnd) =>
                  if pEnd == buf.size then some (.creditsAck sid rem) else none
                | none => none
          else if tag == 10 then
            if hasProof then none
            else
              match readFixed32 buf p with
              | none => none
              | some (sid, p1) =>
                match readBool buf p1 with
                | none => none
                | some (peer, p2) =>
                  match readBytes buf p2 with
                  | some (pl, pEnd) =>
                    if pEnd == buf.size then some (.pairRelayAck sid peer pl) else none
                  | none => none
          else none

-- ============================================================================
-- Credit-Based Backpressure Subscriptions (`SubState`, `SubManager`)
-- ============================================================================

/-- One server-pushed subscription event frame. -/
structure SubEvent where
  seq : UInt64
  frameType : UInt8
  payload : ByteArray
  deriving Inhabited

/-- Encodes a subscription data-stream frame: `varint(frameType) || varint(payload.size) || payload`
(NATIVE-PROTOCOL.md §5.1). -/
def encodeSubFrame (frameType : UInt8) (payload : ByteArray) : ByteArray :=
  Quic.pushVarint (Quic.pushVarint ByteArray.empty frameType.toUInt64) payload.size.toUInt64 ++ payload

/-- Decodes one subscription data-stream frame starting at `pos`. -/
def decodeSubFrame (buf : ByteArray) (pos : Nat) : Option (UInt8 × ByteArray × Nat) :=
  let rTy := Quic.readVarint buf pos
  if !rTy.ok || rTy.val > 255 then none
  else
    let rLen := Quic.readVarint buf rTy.nextPos
    if !rLen.ok then none
    else
      let len := rLen.val.toNat
      if len > buf.size - rLen.nextPos then none
      else
        let endPos := rLen.nextPos + len
        some (rTy.val.toUInt8, buf.extract rLen.nextPos endPos, endPos)

/-- Active subscription state with explicit credit-based backpressure. -/
structure SubState where
  subId : UInt64
  filter : SubFilter
  nextSeq : UInt64
  credits : UInt64
  maxCredits : UInt64
  delivered : UInt64
  withProof : Bool
  closed : Bool
  deriving Inhabited

/-- Adds `delta` credits with overflow-free saturation clamped at `s.maxCredits`. -/
def SubState.grantCredits (s : SubState) (delta : UInt64) : SubState :=
  let capped :=
    if s.credits >= s.maxCredits then s.maxCredits
    else
      let room := s.maxCredits - s.credits
      if delta >= room then s.maxCredits
      else s.credits + delta
  { s with credits := capped }

/-- Attempts to emit `ev` to subscription `s`. Strictly enforces backpressure:
NEVER emits if `s.closed` or `s.credits == 0`; otherwise emits `some ev`, decrements `credits`
by 1, increments `delivered` by 1, and advances `nextSeq := ev.seq + 1`. -/
def SubState.tryPush (s : SubState) (ev : SubEvent) : Option SubEvent × SubState :=
  if s.closed || s.credits == 0 then
    (none, s)
  else
    (some ev, { s with credits := s.credits - 1, delivered := s.delivered + 1, nextSeq := ev.seq + 1 })

/-- Server-side manager enforcing retained checkpoint window `[lowestRetained, highestRetained]`
and subscription limits. -/
structure SubManager where
  lowestRetained : UInt64
  highestRetained : UInt64
  maxSubs : Nat
  defaultMaxCredits : UInt64
  nextSubId : UInt64
  subs : Array SubState
  deriving Inhabited

def SubManager.init (lowestRetained highestRetained : UInt64)
    (maxSubs : Nat) (maxCredits : UInt64) : SubManager :=
  ⟨lowestRetained, highestRetained, maxSubs, maxCredits, 1, #[]⟩

inductive CreateSubResult where
  | ok (sub : SubState) (mgr : SubManager)
  | err (code : NativeError) (detail : UInt64)
  deriving Inhabited

/-- Creates a new subscription starting at `startSeqOpt` (`none` = live tip `highestRetained + 1`).
Strictly rejects `startSeq < m.lowestRetained` with `.err .pruned m.lowestRetained`! -/
def SubManager.createSub (m : SubManager) (filter : SubFilter) (startSeqOpt : Option UInt64)
    (initialCredits : UInt64) (withProof : Bool) : CreateSubResult :=
  if m.subs.size >= m.maxSubs then
    .err .rateLimited 0
  else
    match startSeqOpt with
    | some startSeq =>
      if startSeq < m.lowestRetained then
        .err .pruned m.lowestRetained
      else if startSeq > m.highestRetained + 1 then
        .err .badRequest m.highestRetained
      else
        let initCred := if initialCredits > m.defaultMaxCredits then m.defaultMaxCredits else initialCredits
        let sub : SubState :=
          ⟨m.nextSubId, filter, startSeq, initCred, m.defaultMaxCredits, 0, withProof, false⟩
        let m1 := { m with nextSubId := m.nextSubId + 1, subs := m.subs.push sub }
        .ok sub m1
    | none =>
      let initCred := if initialCredits > m.defaultMaxCredits then m.defaultMaxCredits else initialCredits
      let sub : SubState :=
        ⟨m.nextSubId, filter, m.highestRetained + 1, initCred, m.defaultMaxCredits, 0, withProof, false⟩
      let m1 := { m with nextSubId := m.nextSubId + 1, subs := m.subs.push sub }
      .ok sub m1

def SubManager.findSubIdx (m : SubManager) (subId : UInt64) : Option Nat := Id.run do
  for i in [0:m.subs.size] do
    if m.subs[i]!.subId == subId then
      return some i
  return none

def SubManager.grantCredits (m : SubManager) (subId delta : UInt64) : Option (UInt64 × SubManager) :=
  match m.findSubIdx subId with
  | none => none
  | some idx =>
    let s1 := m.subs[idx]!.grantCredits delta
    some (s1.credits, { m with subs := m.subs.set! idx s1 })

def SubManager.pushToSub (m : SubManager) (subId : UInt64) (ev : SubEvent) :
    Option (Option SubEvent × SubManager) :=
  match m.findSubIdx subId with
  | none => none
  | some idx =>
    let (emitted, s1) := m.subs[idx]!.tryPush ev
    some (emitted, { m with subs := m.subs.set! idx s1 })

def SubManager.closeSub (m : SubManager) (subId : UInt64) : SubManager :=
  match m.findSubIdx subId with
  | none => m
  | some idx =>
    let s1 := { m.subs[idx]! with closed := true }
    { m with subs := m.subs.set! idx s1 }

-- ============================================================================
-- Weighted Round-Robin Fair Queue (`FairQueue`)
-- ============================================================================

/-- Per-subscriber scheduling entry in `FairQueue`. -/
structure FairEntry where
  subId : UInt64
  weight : Nat
  credits : UInt64
  pendingCount : Nat
  quantumLeft : Nat
  servedTotal : Nat
  deriving Inhabited

/-- A subscriber is eligible for dispatch iff it holds `credits > 0` and has `pendingCount > 0`. -/
def FairEntry.isEligible (e : FairEntry) : Bool :=
  e.credits > 0 && e.pendingCount > 0

/-- Starvation-free weighted round-robin scheduler across active subscribers. -/
structure FairQueue where
  entries : Array FairEntry
  cursor : Nat
  maxCapacity : Nat
  deriving Inhabited

def FairQueue.init (maxCapacity : Nat) : FairQueue :=
  ⟨#[], 0, maxCapacity⟩

def FairQueue.totalPending (q : FairQueue) : Nat := Id.run do
  let mut total := 0
  for i in [0:q.entries.size] do
    total := total + q.entries[i]!.pendingCount
  return total

def FairQueue.addSubscriber (q : FairQueue) (subId : UInt64) (weight : Nat)
    (initialCredits : UInt64) (pendingCount : Nat) : FairQueue :=
  let effW := if weight == 0 then 1 else weight
  let e : FairEntry := ⟨subId, effW, initialCredits, pendingCount, effW, 0⟩
  { q with entries := q.entries.push e }

def FairQueue.findEntryIdx (q : FairQueue) (subId : UInt64) : Option Nat := Id.run do
  for i in [0:q.entries.size] do
    if q.entries[i]!.subId == subId then
      return some i
  return none

def FairQueue.enqueuePending (q : FairQueue) (subId : UInt64) (count : Nat) : Option FairQueue :=
  if q.totalPending + count > q.maxCapacity then none
  else
    match q.findEntryIdx subId with
    | none => none
    | some idx =>
      let e := q.entries[idx]!
      let e1 := { e with pendingCount := e.pendingCount + count }
      some { q with entries := q.entries.set! idx e1 }

def FairQueue.grantCredits (q : FairQueue) (subId : UInt64) (delta maxCredits : UInt64) : FairQueue :=
  match q.findEntryIdx subId with
  | none => q
  | some idx =>
    let e := q.entries[idx]!
    let capped :=
      if e.credits >= maxCredits then maxCredits
      else
        let room := maxCredits - e.credits
        if delta >= room then maxCredits else e.credits + delta
    { q with entries := q.entries.set! idx { e with credits := capped } }

/-- Structurally recursive cyclic scan starting at `start` for the first eligible subscriber. -/
def findEligibleAux (entries : Array FairEntry) (start step : Nat) (rem : Nat) : Option Nat :=
  if rem < 1 then none
  else
    let idx := (start + step) % entries.size
    if entries[idx]!.isEligible then some idx
    else findEligibleAux entries start (step + 1) (rem - 1)

/-- Selects the next eligible subscriber in weighted round-robin order, consumes 1 credit and
1 pending item, increments `servedTotal`, and advances `cursor` cleanly whenever the subscriber's
quantum expires or it becomes ineligible. Returns `some (idx, subId, updatedQueue)`. -/
def FairQueue.dequeueNext (q : FairQueue) : Option (Nat × UInt64 × FairQueue) :=
  if q.entries.size == 0 then none
  else
    let start := q.cursor % q.entries.size
    match findEligibleAux q.entries start 0 q.entries.size with
    | none => none
    | some idx =>
      let e := q.entries[idx]!
      let effW := if e.weight == 0 then 1 else e.weight
      let newCredits := e.credits - 1
      let newPending := e.pendingCount - 1
      let quantumDone := e.quantumLeft <= 1 || newCredits == 0 || newPending == 0
      let nextQuantum := if quantumDone then effW else e.quantumLeft - 1
      let e1 : FairEntry :=
        { e with
          credits := newCredits,
          pendingCount := newPending,
          quantumLeft := nextQuantum,
          servedTotal := e.servedTotal + 1 }
      let nextCursor := if quantumDone then (idx + 1) % q.entries.size else idx
      some (idx, e.subId, { q with entries := q.entries.set! idx e1, cursor := nextCursor })

-- ============================================================================
-- PairRelay Channel State Machine & Framing (NATIVE-PROTOCOL.md §4.3)
-- ============================================================================

/-- Encodes a `PairRelay` stream frame: `varint(frameType) || varint(payload.size) || payload`. -/
def encodeRelayFrame (frameType : UInt64) (payload : ByteArray) : ByteArray :=
  Quic.pushVarint (Quic.pushVarint ByteArray.empty frameType) payload.size.toUInt64 ++ payload

/-- Decodes one `PairRelay` stream frame starting at `pos`. -/
def decodeRelayFrame (buf : ByteArray) (pos : Nat) : Option (UInt64 × ByteArray × Nat) :=
  let rTy := Quic.readVarint buf pos
  if !rTy.ok then none
  else
    let rLen := Quic.readVarint buf rTy.nextPos
    if !rLen.ok then none
    else
      let len := rLen.val.toNat
      if len > buf.size - rLen.nextPos then none
      else
        let endPos := rLen.nextPos + len
        some (rTy.val, buf.extract rLen.nextPos endPos, endPos)

structure PairRelayChannel where
  sessionId : ByteArray
  dappClaim : Option ByteArray
  walletClaim : Option ByteArray
  dappConnected : Bool
  walletConnected : Bool
  toDappBuf : Array ByteArray
  toDappBytes : Nat
  toWalletBuf : Array ByteArray
  toWalletBytes : Nat
  expiresAtMs : UInt64
  deriving Inhabited

def PairRelayChannel.init (sessionId : ByteArray) (expiresAtMs : UInt64) : PairRelayChannel :=
  ⟨sessionId, none, none, false, false, #[], 0, #[], 0, expiresAtMs⟩

inductive PairRelayJoinResult where
  | ok (peerPresent : Bool) (flushedFrames : Array ByteArray) (ch : PairRelayChannel)
  | err (code : NativeError)
  deriving Inhabited

/-- Joins a dapp (`role = 0`) or wallet (`role = 1`) to a `PairRelayChannel`, enforcing claim
secret binding (`permissionDenied` on mismatch) and channel expiry (`timeout`). -/
def PairRelayChannel.join (ch : PairRelayChannel) (role : UInt8) (claim : ByteArray)
    (nowMs : UInt64) : PairRelayJoinResult :=
  if nowMs >= ch.expiresAtMs then .err .timeout
  else if claim.size != 32 then .err .badRequest
  else if role == relayRoleDapp then
    match ch.dappClaim with
    | some prev =>
      if prev != claim then .err .permissionDenied
      else
        let ch1 := { ch with dappConnected := true, toDappBuf := #[], toDappBytes := 0 }
        .ok ch.walletConnected ch.toDappBuf ch1
    | none =>
      let ch1 := { ch with dappClaim := some claim, dappConnected := true, toDappBuf := #[], toDappBytes := 0 }
      .ok ch.walletConnected ch.toDappBuf ch1
  else if role == relayRoleWallet then
    match ch.walletClaim with
    | some prev =>
      if prev != claim then .err .permissionDenied
      else
        let ch1 := { ch with walletConnected := true, toWalletBuf := #[], toWalletBytes := 0 }
        .ok ch.dappConnected ch.toWalletBuf ch1
    | none =>
      let ch1 := { ch with walletClaim := some claim, walletConnected := true, toWalletBuf := #[], toWalletBytes := 0 }
      .ok ch.dappConnected ch.toWalletBuf ch1
  else .err .badRequest

inductive PairRelaySendResult where
  | delivered (payload : ByteArray) (ch : PairRelayChannel)
  | buffered (ch : PairRelayChannel)
  | err (code : NativeError)
  deriving Inhabited

/-- Relays an opaque ciphertext payload (`1..=65536` bytes) from `senderRole` to the peer role.
Buffers up to `64` frames and `256 KiB` while the peer is absent. -/
def PairRelayChannel.sendData (ch : PairRelayChannel) (senderRole : UInt8) (payload : ByteArray)
    (nowMs : UInt64) : PairRelaySendResult :=
  if nowMs >= ch.expiresAtMs then .err .timeout
  else if payload.size == 0 || payload.size > relayMaxPayloadBytes then .err .tooLarge
  else if senderRole == relayRoleDapp then
    if !ch.dappConnected then .err .permissionDenied
    else if ch.walletConnected then .delivered payload ch
    else if ch.toWalletBuf.size >= relayMaxBufferedFrames ||
            ch.toWalletBytes + payload.size > relayMaxBufferedBytes then
      .err .tooLarge
    else
      .buffered { ch with
        toWalletBuf := ch.toWalletBuf.push payload,
        toWalletBytes := ch.toWalletBytes + payload.size }
  else if senderRole == relayRoleWallet then
    if !ch.walletConnected then .err .permissionDenied
    else if ch.dappConnected then .delivered payload ch
    else if ch.toDappBuf.size >= relayMaxBufferedFrames ||
            ch.toDappBytes + payload.size > relayMaxBufferedBytes then
      .err .tooLarge
    else
      .buffered { ch with
        toDappBuf := ch.toDappBuf.push payload,
        toDappBytes := ch.toDappBytes + payload.size }
  else .err .badRequest

end Sui.NativeProto
