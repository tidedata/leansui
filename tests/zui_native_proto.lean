import Net.Http3
import Sui.NativeProto
import Crypto.Ed25519
import Crypto.Blake2b

/-!
Comprehensive runnable native test suite (`build/leanc-host` + Lean 4.36.0) for Workstream F:
1. `Net.Http3`: RFC 9114 HTTP/3 frames (`DATA`/`HEADERS`/`SETTINGS`/`GOAWAY`/etc.), truncation
   rejection, `SETTINGS` round-trip + duplicate-ID & forbidden-H2 rejection, RFC 9204 QPACK
   prefix integers, static-table + name-ref + literal + Huffman header blocks, 0-dynamic-table
   rejections, unidirectional stream headers, WebTransport uni/bidi headers, capsules, and
   Extended CONNECT validation.
2. `Sui.NativeProto`: `zui/1` `Hello` handshake & Ed25519 server-key pinning, `AgentPass` Ed25519
   sign/verify + tamper/expiry/scope rejection + `AuthGate` token-bucket rate limiting, all
   `NativeReq`/`NativeResp`/`NativeError` (`0..17`) BCS round-trips, `ProofBundle` round-trip,
   `PairRelay` channel buffering/claim-auth/framing, credit-based subscription backpressure &
   pruned-resume rejection, and starvation-free weighted round-robin `FairQueue` scheduling.
-/

open Net.Http3
open Sui.NativeProto

def check (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"PASS  {name}"
    return true
  else
    IO.println s!"FAIL  {name}"
    return false

def mk32 (tag : String) : ByteArray :=
  Blake2b.hash256 tag.toUTF8

def bytesOf (arr : Array UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity arr.size
  for i in [0:arr.size] do
    out := out.push arr[i]!
  return out

def optStrEq (a b : Option String) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

def optU64Eq (a b : Option UInt64) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

def optBytesEq (a b : Option ByteArray) : Bool :=
  match a, b with
  | none, none => true
  | some x, some y => x == y
  | _, _ => false

def headersEq (a b : Array QpackHeader) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]!.name != b[i]!.name || a[i]!.value != b[i]!.value then return false
  return true

def settingsEq (a b : Array H3Setting) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]!.id != b[i]!.id || a[i]!.value != b[i]!.value then return false
  return true

def arrBytesEq (a b : Array ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then return false
  return true

def objectResultEq (a b : ObjectResult) : Bool :=
  match a, b with
  | .found v1 d1 o1, .found v2 d2 o2 => v1 == v2 && d1 == d2 && o1 == o2
  | .notFound, .notFound => true
  | .deleted v1 k1, .deleted v2 k2 => v1 == v2 && k1 == k2
  | .versionNotFound, .versionNotFound => true
  | _, _ => false

def subFilterEq (a b : SubFilter) : Bool :=
  match a, b with
  | .checkpoints, .checkpoints => true
  | .address a1 r1, .address a2 r2 => a1 == a2 && r1 == r2
  | .objects i1, .objects i2 => arrBytesEq i1 i2
  | .eventType p1, .eventType p2 => p1 == p2
  | .package p1, .package p2 => p1 == p2
  | _, _ => false

def proofBundleEq (a b : ProofBundle) : Bool := Id.run do
  if a.checkpoints.size != b.checkpoints.size || a.items.size != b.items.size then return false
  for i in [0:a.checkpoints.size] do
    let c1 := a.checkpoints[i]!
    let c2 := b.checkpoints[i]!
    if c1.summaryBcs != c2.summaryBcs || c1.certBcs != c2.certBcs || c1.contentsBcs != c2.contentsBcs then
      return false
  for i in [0:a.items.size] do
    let ok := match a.items[i]!, b.items[i]! with
      | .none, .none => true
      | .tx i1 e1, .tx i2 e2 => i1 == i2 && e1 == e2
      | .object i1 e1, .object i2 e2 => i1 == i2 && e1 == e2
      | _, _ => false
    if !ok then return false
  return true

def testHttp3Frames : IO Bool := do
  let mut ok := true
  -- DATA, HEADERS, SETTINGS, GOAWAY, CANCEL_PUSH, PUSH_PROMISE, MAX_PUSH_ID, WEBTRANSPORT_STREAM
  let fData : H3Frame := ⟨frameData, "hello http3 payload".toUTF8⟩
  let fHdr : H3Frame := ⟨frameHeaders, encodeHeaderBlock (buildWtConnectResponseHeaders "200")⟩
  let fSet : H3Frame := ⟨frameSettings, encodeSettingsPayload defaultWebTransportSettings⟩
  let fGo : H3Frame := ⟨frameGoaway, Quic.pushVarint ByteArray.empty 4096⟩
  let fWt : H3Frame := ⟨frameWebTransportStream, "wt-stream-body".toUTF8⟩
  let stream := encodeFrame fData ++ encodeFrame fHdr ++ encodeFrame fSet ++ encodeFrame fGo ++ encodeFrame fWt
  let d1 := decodeFrame stream 0
  let roundOk := match d1 with
    | some (g1, p1) =>
      g1.frameType == frameData && g1.payload == fData.payload &&
      match decodeFrame stream p1 with
      | some (g2, p2) =>
        g2.frameType == frameHeaders && g2.payload == fHdr.payload &&
        match decodeFrame stream p2 with
        | some (g3, p3) =>
          g3.frameType == frameSettings && g3.payload == fSet.payload &&
          match decodeFrame stream p3 with
          | some (g4, p4) =>
            g4.frameType == frameGoaway && optU64Eq (decodeGoawayPayload g4.payload) (some 4096) &&
            match decodeFrame stream p4 with
            | some (g5, p5) =>
              g5.frameType == frameWebTransportStream && g5.payload == fWt.payload && p5 == stream.size
            | none => false
          | none => false
        | none => false
      | none => false
    | none => false
  ok := (← check "h3: multi-frame DATA/HEADERS/SETTINGS/GOAWAY/WT round-trip" roundOk) && ok

  -- Truncation / EOF rejection
  let encGo := encodeGoawayFrame 12345
  let truncOk :=
    (decodeFrame ByteArray.empty 0).isNone &&
    (decodeFrame (encGo.extract 0 (encGo.size - 1)) 0).isNone &&
    (decodeFrame (bytesOf #[0x00, 0x05, 0x61, 0x62]) 0).isNone
  ok := (← check "h3: strict truncation & EOF rejection" truncOk) && ok

  -- SETTINGS round-trip & duplicate-ID / forbidden HTTP/2 setting rejection
  let setBytes := encodeSettingsPayload defaultWebTransportSettings
  let setRoundOk := match decodeSettingsPayload setBytes with
    | some got =>
      settingsEq got defaultWebTransportSettings &&
      optU64Eq (getSetting got settingEnableConnectProtocol) (some 1) &&
      optU64Eq (getSetting got settingH3Datagram) (some 1) &&
      optU64Eq (getSetting got settingEnableWebTransport) (some 1)
    | none => false
  ok := (← check "h3: SETTINGS WebTransport round-trip" setRoundOk) && ok

  let dupPayload := encodeSettingsPayload #[⟨settingH3Datagram, 1⟩, ⟨settingEnableConnectProtocol, 1⟩, ⟨settingH3Datagram, 0⟩]
  let h2ForbiddenPayload := encodeSettingsPayload #[⟨0x02, 1⟩]
  let truncSettingPayload := Quic.pushVarint ByteArray.empty settingH3Datagram
  let setRejectOk :=
    (decodeSettingsPayload dupPayload).isNone &&
    (decodeSettingsPayload h2ForbiddenPayload).isNone &&
    (decodeSettingsPayload truncSettingPayload).isNone
  ok := (← check "h3: SETTINGS duplicate-ID & forbidden-H2 rejection" setRejectOk) && ok
  return ok

def testQpackAndWebTransport : IO Bool := do
  let mut ok := true
  -- Prefix integer round-trips (single-byte and multi-byte across prefix widths 3..8)
  let mut prefOk := true
  let widths : Array Nat := #[3, 4, 6, 7, 8]
  let vals : Array Nat := #[0, 1, 6, 7, 14, 15, 62, 63, 127, 128, 1337, 65535, 1000000]
  for w in widths do
    for v in vals do
      let enc := pushPrefixInt ByteArray.empty 0x00 w v
      match readPrefixInt enc 0 w with
      | some (got, nextP) =>
        if got != v || nextP != enc.size then prefOk := false
      | none => prefOk := false
  ok := (← check "qpack: prefix integer single & multi-byte round-trips" prefOk) && ok

  -- RFC 9204 Appendix B.1 literal with static name reference exact wire bytes
  let b1Wire := bytesOf #[0x00, 0x00, 0x51, 0x0b] ++ "/index.html".toUTF8
  let b1Ok := match decodeHeaderBlock b1Wire with
    | some hdrs =>
      hdrs.size == 1 && hdrs[0]!.name == ":path" && hdrs[0]!.value == "/index.html" &&
      encodeHeaderBlock hdrs == b1Wire
    | none => false
  ok := (← check "qpack: RFC 9204 B.1 exact byte parity" b1Ok) && ok

  -- Indexed static + Huffman value (RFC 7541 C.4.1 www.example.com) + literal name
  let huffBlock := bytesOf #[
    0x00, 0x00, 0xCF, 0x50, 0x8c,
    0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff,
    0x23, 120, 45, 97, 0x01, 98
  ]
  let huffOk := match decodeHeaderBlock huffBlock with
    | some hdrs =>
      hdrs.size == 3 &&
      hdrs[0]!.name == ":method" && hdrs[0]!.value == "CONNECT" &&
      hdrs[1]!.name == ":authority" && hdrs[1]!.value == "www.example.com" &&
      hdrs[2]!.name == "x-a" && hdrs[2]!.value == "b"
    | none => false
  ok := (← check "qpack: static indexed + Huffman value + literal name" huffOk) && ok

  -- Chrome-like WebTransport CONNECT round-trip + validation
  let reqHdrs := (buildWtConnectHeaders "localhost:9443" "/zui/1?token=qtok99&v=1" (some "https://wallet.zui.dev")).push
    ⟨"content-type", "application/octet-stream"⟩
  let encReq := encodeHeaderBlock reqHdrs
  let wtConnectOk := match decodeHeaderBlock encReq with
    | some dec =>
      let v1 := validateWtConnect dec zuiWtPath
      let withBearer := dec.push ⟨"authorization", "Bearer btok77"⟩
      let v2 := validateWtConnect withBearer zuiWtPath
      let wrongPath := validateWtConnect (buildWtConnectHeaders "localhost:9443" "/zui/2" none) zuiWtPath
      let wrongMethod := validateWtConnect #[⟨":method", "GET"⟩, ⟨":path", "/zui/1"⟩] zuiWtPath
      headersEq dec reqHdrs &&
      v1.accepted && v1.status == "200" && optStrEq v1.token (some "qtok99") &&
      v2.accepted && v2.status == "200" && optStrEq v2.token (some "btok77") &&
      !wrongPath.accepted && wrongPath.status == "404" &&
      !wrongMethod.accepted && wrongMethod.status == "405"
    | none => false
  ok := (← check "qpack+wt: CONNECT headers round-trip & token precedence" wtConnectOk) && ok

  -- 0-dynamic-table rejections
  let dynRejectOk :=
    (decodeHeaderBlock (bytesOf #[0x01, 0x00, 0xC1])).isNone && -- nonzero RIC
    (decodeHeaderBlock (bytesOf #[0x00, 0x01, 0xC1])).isNone && -- nonzero DeltaBase
    (decodeHeaderBlock (bytesOf #[0x00, 0x00, 0x80])).isNone && -- dynamic indexed
    (decodeHeaderBlock (bytesOf #[0x00, 0x00, 0x40, 0x00])).isNone && -- dynamic name ref
    (decodeHeaderBlock (bytesOf #[0x00, 0x00, 0x10])).isNone && -- post-base
    (decodeHeaderBlock (bytesOf #[0x00, 0x00, 0xFF, 0x7F])).isNone -- static idx OOB
  ok := (← check "qpack: 0-dynamic-table & OOB rejections" dynRejectOk) && ok

  -- Uni stream headers & WebTransport uni/bidi headers + Close capsule + error mapping
  let uniOk :=
    match decodeUniStreamHeader (encodeUniStreamHeader streamTypeControl) 0 with
    | some (.control, 1) =>
      match decodeUniStreamHeader (encodeUniStreamHeader streamTypeQpackEncoder) 0 with
      | some (.qpackEncoder, 1) =>
        match decodeUniStreamHeader (encodeUniStreamHeader streamTypeQpackDecoder) 0 with
        | some (.qpackDecoder, 1) =>
          match decodeUniStreamHeader (encodeUniStreamHeader streamTypeWebTransportUni) 0 with
          | some (.webTransportUni, 2) => true
          | _ => false
        | _ => false
      | _ => false
    | _ => false
  ok := (← check "h3: unidirectional stream type headers" uniOk) && ok

  let wtUniBytes := encodeWtUniHeader 16384 ++ "tail".toUTF8
  let wtBidiBytes := encodeWtBidiHeader 42 ++ "rpc".toUTF8
  let wtHdrOk :=
    (match decodeWtUniHeader wtUniBytes 0 with
     | some (sid, p) => sid == 16384 && wtUniBytes.extract p wtUniBytes.size == "tail".toUTF8
     | none => false) &&
    (match decodeWtBidiHeader wtBidiBytes 0 with
     | some (sid, p) => sid == 42 && wtBidiBytes.extract p wtBidiBytes.size == "rpc".toUTF8
     | none => false) &&
    (decodeWtUniHeader wtBidiBytes 0).isNone &&
    (decodeWtBidiHeader wtUniBytes 0).isNone
  ok := (← check "wt: uni (0x54) & bidi (0x41) stream header round-trip" wtHdrOk) && ok

  let capBytes := encodeCloseSessionCapsule 7 "bye"
  let capOk :=
    (match decodeCloseSessionCapsule capBytes 0 with
     | some (code, msg, p) => code == 7 && msg == "bye" && p == capBytes.size
     | none => false) &&
    wtErrorCode 0 == 0x52e4a40fa8db &&
    wtErrorCode 0x1e == 0x52e4a40fa8db + 0x1e + 1 &&
    isReservedId 0x21 && isReservedId 0x40 && !(isReservedId 0x41)
  ok := (← check "wt: CLOSE_SESSION capsule & error code mapping" capOk) && ok
  return ok

def testHelloAndAgentPass : IO Bool := do
  let mut ok := true
  let serverSeed := mk32 "zui-server-identity-seed"
  let serverPub := Ed25519.publicKey serverSeed
  let chainId := mk32 "sui-mainnet-ckpt-0"
  let otherChain := mk32 "sui-testnet-ckpt-0"

  let ch : ClientHello := ⟨1, 1, "lean-sui-client/0.1", some "tok-abc".toUTF8, some chainId, 1, capVerified ||| capSubscriptions⟩
  let sh : ServerHello := ⟨1, 1, "zui/1.0-lean", serverPub, capVerified ||| capZstd ||| capSubscriptions ||| capPairRelay, chainId, 1000, 2500, defaultMaxFrameSize, true⟩

  let helloRtOk :=
    (match decodeClientHello (encodeClientHello ch) with
     | some g =>
       g.protocolVersion == ch.protocolVersion && g.minor == ch.minor && g.clientName == ch.clientName &&
       optBytesEq g.token ch.token && optBytesEq g.expectedChainId ch.expectedChainId &&
       g.minMinor == ch.minMinor && g.requiredCapabilities == ch.requiredCapabilities
     | none => false) &&
    (match decodeServerHello (encodeServerHello sh) with
     | some g =>
       g.protocolVersion == sh.protocolVersion && g.minor == sh.minor && g.serverName == sh.serverName &&
       g.serverPubkey == sh.serverPubkey && g.capabilities == sh.capabilities && g.chainId == sh.chainId &&
       g.lowestSeq == sh.lowestSeq && g.highestSeq == sh.highestSeq && g.maxFrameSize == sh.maxFrameSize &&
       g.authenticated == sh.authenticated
     | none => false)
  ok := (← check "zui/1: ClientHello & ServerHello BCS round-trip" helloRtOk) && ok

  let helloValOk :=
    (validateHello ch sh).isOk &&
    verifyPinnedServerKey serverPub sh &&
    !(verifyPinnedServerKey (mk32 "wrong-server-key") sh) &&
    (validateHello { ch with protocolVersion := 2 } sh).eq .badRequest &&
    (validateHello { ch with expectedChainId := some otherChain } sh).eq .wrongChain &&
    (validateHello { ch with minMinor := 2 } sh).eq .minorUnsupported &&
    (validateHello { ch with requiredCapabilities := capEdgeFeed } sh).eq .featureMissing
  ok := (← check "zui/1: Hello version/chain/minor/capability & key pinning" helloValOk) && ok

  -- AgentPass Ed25519 sign/verify + tamper + expiry + scope + AuthGate rate limiting
  let issuerSeed := mk32 "zui-agentpass-issuer-seed"
  let issuerPub := Ed25519.publicKey issuerSeed
  let otherIssuerPub := Ed25519.publicKey (mk32 "rogue-issuer-seed")
  let subjectA := mk32 "agent-subject-alpha"
  let subjectB := mk32 "agent-subject-beta"

  let payloadA : AgentPassPayload :=
    ⟨issuerPub, subjectA, scopeRead ||| scopeSubscribe, 10000, 20000, 2, 777⟩
  let passA := signAgentPass issuerSeed payloadA
  let passB := signAgentPass issuerSeed ⟨issuerPub, subjectB, scopeRead, 10000, 20000, 1, 778⟩

  let passRtOk := match decodeAgentPass (encodeAgentPass passA) with
    | some g =>
      g.payload.issuer == passA.payload.issuer &&
      g.payload.subject == passA.payload.subject &&
      g.payload.scopes == passA.payload.scopes &&
      g.payload.issuedAtMs == passA.payload.issuedAtMs &&
      g.payload.expiresAtMs == passA.payload.expiresAtMs &&
      g.payload.rateLimitRps == passA.payload.rateLimitRps &&
      g.payload.nonce == passA.payload.nonce &&
      g.signature == passA.signature &&
      (verifyAgentPass issuerPub g 15000 scopeRead).isOk
    | none => false
  ok := (← check "agentpass: Ed25519 sign, BCS round-trip & verify" passRtOk) && ok

  -- Tamper, expiry, not-yet-valid, scope, untrusted issuer
  let tamperedSig : AgentPass :=
    { passA with signature := passA.signature.set! 0 (passA.signature[0]! ^^^ 0x01) }
  let tamperedPayload : AgentPass :=
    { passA with payload := { passA.payload with scopes := scopeAll } }
  let checksOk :=
    (verifyAgentPass issuerPub passA 10000 scopeRead).isOk &&
    (verifyAgentPass issuerPub passA 19999 (scopeRead ||| scopeSubscribe)).isOk &&
    (match verifyAgentPass issuerPub passA 9999 scopeRead with | .notYetValid => true | _ => false) &&
    (match verifyAgentPass issuerPub passA 20000 scopeRead with | .expired => true | _ => false) &&
    (match verifyAgentPass issuerPub passA 15000 scopeSubmit with | .missingScope => true | _ => false) &&
    (match verifyAgentPass otherIssuerPub passA 15000 scopeRead with | .untrustedIssuer => true | _ => false) &&
    (match verifyAgentPass issuerPub tamperedSig 15000 scopeRead with | .badSignature => true | _ => false) &&
    (match verifyAgentPass issuerPub tamperedPayload 15000 scopeRead with | .badSignature => true | _ => false)
  ok := (← check "agentpass: tamper, expiry, time-window, issuer & scope rejections" checksOk) && ok

  -- AuthGate token-bucket rate limiting (2 RPS for subjectA, independent bucket for subjectB)
  let g0 := AuthGate.init issuerPub
  let (e1, _, g1) := g0.admit passA 15000 scopeRead -- tokens: 2000 -> 1000
  let (e2, _, g2) := g1.admit passA 15000 scopeRead -- tokens: 1000 -> 0
  let (e3, retry3, g3) := g2.admit passA 15000 scopeRead -- rate limited! retry = 500ms
  let (eB, _, g4) := g3.admit passB 15000 scopeRead -- independent subjectB succeeds!
  let (e4, _, g5) := g4.admit passA 15499 scopeRead -- 499ms elapsed -> 998 milli-tokens -> still limited
  let (e5, _, _) := g5.admit passA 15500 scopeRead -- 500ms elapsed -> 1000 milli-tokens -> allowed!
  let gateOk :=
    e1.isOk && e2.isOk && e3.eq .rateLimited && retry3 == 500 &&
    eB.isOk && e4.eq .rateLimited && e5.isOk
  ok := (← check "agentpass: AuthGate token-bucket rate limiting & refill" gateOk) && ok
  return ok

def testNativeRpcAndPairRelay : IO Bool := do
  let mut ok := true
  -- Error code 0..17 exact bijection
  let mut errCodeOk := true
  for c in [0:18] do
    match NativeError.fromCode c.toUInt32 with
    | some e => if e.toCode != c.toUInt32 then errCodeOk := false
    | none => errCodeOk := false
  if (NativeError.fromCode 18).isSome then errCodeOk := false
  ok := (← check "zui/1: NativeError 0..17 code bijection" errCodeOk) && ok

  -- Requests round-trips across ALL 11 variants
  let id1 := mk32 "obj-1"
  let id2 := mk32 "obj-2"
  let dig1 := mk32 "tx-1"
  let owner1 := mk32 "owner-1"
  let sess1 := mk32 "relay-session-1"
  let claim1 := mk32 "dapp-claim-secret"
  let chainId := mk32 "chain-id-0"
  let serverPub := Ed25519.publicKey (mk32 "srv-seed")

  let rHello := NativeReq.hello ⟨1, 1, "cli", none, some chainId, 1, capVerified⟩
  let rGetObj := NativeReq.getObject id1 (some 42) true
  let rMulti := NativeReq.multiGetObjects #[⟨id1, none⟩, ⟨id2, some 7⟩] true
  let rCkpt := NativeReq.getCheckpoint (some 500) (partContents ||| partTx) true
  let rTx := NativeReq.getTransaction dig1 (partTx ||| partEffects ||| partEvents) true
  let rIdx := NativeReq.queryIndex owner1 (some "0x2::coin::Coin<0x2::sui::SUI>") (some "cur1".toUTF8) 50
  let rSim := NativeReq.simulate "raw-tx-data-bcs".toUTF8 0x03
  let rSub := NativeReq.submitTx "tx-bcs".toUTF8 #["sig1".toUTF8, "sig2".toUTF8] 2
  let rSubscribe := NativeReq.subscribe (.eventType "0x2::coin::Coin") (some 1000) partEvents 32 true
  let rCred := NativeReq.grantCredits 9 16
  let rRelay := NativeReq.pairRelay sess1 relayRoleDapp claim1 "e2ee-ciphertext".toUTF8

  let reqRtOk :=
    (match decodeNativeReq (encodeNativeReq rHello) with | some (.hello h) => h.clientName == "cli" | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rGetObj) with | some (.getObject i v wp) => i == id1 && optU64Eq v (some 42) && wp | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rMulti) with | some (.multiGetObjects ks wp) => ks.size == 2 && ks[1]!.id == id2 && wp | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rCkpt) with | some (.getCheckpoint s p wp) => optU64Eq s (some 500) && p == (partContents ||| partTx) && wp | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rTx) with | some (.getTransaction d p wp) => d == dig1 && p == 0x0e && wp | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rIdx) with | some (.queryIndex o tf cu li) => o == owner1 && optStrEq tf (some "0x2::coin::Coin<0x2::sui::SUI>") && optBytesEq cu (some "cur1".toUTF8) && li == 50 | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rSim) with | some (.simulate tx f) => tx == "raw-tx-data-bcs".toUTF8 && f == 0x03 | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rSub) with | some (.submitTx tx ss w) => tx == "tx-bcs".toUTF8 && ss.size == 2 && w == 2 | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rSubscribe) with | some (.subscribe fl ss pt cr wp) => subFilterEq fl (.eventType "0x2::coin::Coin") && optU64Eq ss (some 1000) && pt == partEvents && cr == 32 && wp | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rCred) with | some (.grantCredits sid dl) => sid == 9 && dl == 16 | _ => false) &&
    (match decodeNativeReq (encodeNativeReq rRelay) with | some (.pairRelay s r cl pl) => s == sess1 && r == relayRoleDapp && cl == claim1 && pl == "e2ee-ciphertext".toUTF8 | _ => false)
  ok := (← check "zui/1: all 11 NativeReq variants BCS round-trip" reqRtOk) && ok

  -- ProofBundle & NativeResp round-trips
  let bundle : ProofBundle :=
    ⟨#[⟨"sum-bcs".toUTF8, "bls-cert-bcs".toUTF8, "contents-bcs".toUTF8⟩],
     #[.object 0 "effects-bcs".toUTF8, .tx 0 "tx-effects-bcs".toUTF8, .none]⟩
  let pbRtOk := match decodeProofBundle (encodeProofBundle bundle) with
    | some g => proofBundleEq g bundle
    | none => false
  ok := (← check "zui/1: ProofBundle BCS round-trip" pbRtOk) && ok

  let respHello := NativeResp.hello ⟨1, 1, "zui/1", serverPub, capVerified, chainId, 10, 99, defaultMaxFrameSize, true⟩
  let respObj := NativeResp.object (.found 42 id2 "raw-obj-bcs".toUTF8) (some bundle)
  let respCkpt := NativeResp.checkpoint 500 "sum-bcs".toUTF8 (some "ct-bcs".toUTF8) #["tx0".toUTF8] none
  let respTx := NativeResp.transaction dig1 500 (some "tx".toUTF8) (some "eff".toUTF8) none (some bundle)
  let respIdx := NativeResp.indexPage #[.found 1 id1 "o1".toUTF8] (some "next".toUTF8) 500
  let respSim := NativeResp.simulateResult "eff".toUTF8 none #["out1".toUTF8] none
  let respSub := NativeResp.submitResult dig1 (some "eff".toUTF8) (some 501)
  let respSubAck := NativeResp.subscribeAck 7 1000 500
  let respCredAck := NativeResp.creditsAck 7 48
  let respRelay := NativeResp.pairRelayAck sess1 true "cipher".toUTF8
  let respErr := NativeResp.err ⟨.pruned, "checkpoint pruned", pushU64 ByteArray.empty 500⟩

  let respRtOk :=
    (match decodeNativeResp (encodeNativeResp respHello) with | some (.hello h) => h.highestSeq == 99 | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respObj) with | some (.object r (some p)) => objectResultEq r (.found 42 id2 "raw-obj-bcs".toUTF8) && proofBundleEq p bundle | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respCkpt) with | some (.checkpoint s sm ct ts none) => s == 500 && sm == "sum-bcs".toUTF8 && optBytesEq ct (some "ct-bcs".toUTF8) && ts.size == 1 | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respTx) with | some (.transaction d sq tx ef ev (some p)) => d == dig1 && sq == 500 && optBytesEq tx (some "tx".toUTF8) && optBytesEq ef (some "eff".toUTF8) && ev.isNone && proofBundleEq p bundle | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respIdx) with | some (.indexPage os nc ao) => os.size == 1 && optBytesEq nc (some "next".toUTF8) && ao == 500 | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respSim) with | some (.simulateResult ef ev os ee) => ef == "eff".toUTF8 && ev.isNone && os.size == 1 && ee.isNone | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respSub) with | some (.submitResult d ef cs) => d == dig1 && optBytesEq ef (some "eff".toUTF8) && optU64Eq cs (some 501) | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respSubAck) with | some (.subscribeAck a b c) => a == 7 && b == 1000 && c == 500 | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respCredAck) with | some (.creditsAck a b) => a == 7 && b == 48 | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respRelay) with | some (.pairRelayAck s pr pl) => s == sess1 && pr && pl == "cipher".toUTF8 | _ => false) &&
    (match decodeNativeResp (encodeNativeResp respErr) with | some (.err eb) => eb.code.eq .pruned && eb.message == "checkpoint pruned" && eb.detail == pushU64 ByteArray.empty 500 | _ => false)
  ok := (← check "zui/1: all NativeResp variants + proof & ErrorBody round-trip" respRtOk) && ok

  -- PairRelay channel state machine & framing
  let ch0 := PairRelayChannel.init sess1 50000
  let walletClaim := mk32 "wallet-claim-secret"
  let wrongClaim := mk32 "wrong-claim-secret"
  let relayFlowOk :=
    match ch0.join relayRoleDapp claim1 1000 with
    | .ok false flushed0 ch1 =>
      flushed0.size == 0 &&
      -- Send ciphertext while wallet is absent -> buffered
      match ch1.sendData relayRoleDapp "msg-to-wallet-1".toUTF8 1001 with
      | .buffered ch2 =>
        -- Wrong claim for dapp role -> PERMISSION_DENIED
        let badClaimRejected := match ch2.join relayRoleDapp wrongClaim 1002 with
          | .err .permissionDenied => true | _ => false
        -- Empty payload -> TOO_LARGE
        let emptyRejected := match ch2.sendData relayRoleDapp ByteArray.empty 1002 with
          | .err .tooLarge => true | _ => false
        -- Wallet joins -> flushes buffered frame & sees dapp present!
        match ch2.join relayRoleWallet walletClaim 1003 with
        | .ok true flushedW ch3 =>
          badClaimRejected && emptyRejected &&
          flushedW.size == 1 && flushedW[0]! == "msg-to-wallet-1".toUTF8 &&
          -- Live relay wallet -> dapp
          (match ch3.sendData relayRoleWallet "signed-tx-reply".toUTF8 1004 with
           | .delivered pl _ => pl == "signed-tx-reply".toUTF8
           | _ => false) &&
          -- Expired channel -> TIMEOUT
          (match ch3.sendData relayRoleWallet "late".toUTF8 50000 with
           | .err .timeout => true
           | _ => false)
        | _ => false
      | _ => false
    | _ => false
  let rfBytes := encodeRelayFrame relayFrameData "opaque-e2ee".toUTF8
  let rfOk := match decodeRelayFrame rfBytes 0 with
    | some (ty, pl, p) => ty == relayFrameData && pl == "opaque-e2ee".toUTF8 && p == rfBytes.size
    | none => false
  ok := (← check "zui/1: PairRelay buffering, claim auth, expiry & framing" (relayFlowOk && rfOk)) && ok
  return ok

def testSubscriptionsAndFairQueue : IO Bool := do
  let mut ok := true
  let mgr0 := SubManager.init 1000 2000 16 10

  -- Resume below lowestRetained strictly rejected with ErrPruned
  let prunedRejected := match mgr0.createSub .checkpoints (some 999) 5 true with
    | .err .pruned det => det == 1000
    | _ => false
  ok := (← check "sub: rejects pruned startSeq (< lowestRetained) with ErrPruned" prunedRejected) && ok

  -- Create retained subscription with 2 initial credits
  let subFlowOk := match mgr0.createSub .checkpoints (some 1000) 2 true with
    | .ok sub0 mgr1 =>
      sub0.credits == 2 && sub0.nextSeq == 1000 && sub0.delivered == 0 &&
      let ev1 : SubEvent := ⟨1000, subFrameCheckpoint, "ckpt-1000".toUTF8⟩
      let ev2 : SubEvent := ⟨1001, subFrameCheckpoint, "ckpt-1001".toUTF8⟩
      let ev3 : SubEvent := ⟨1002, subFrameCheckpoint, "ckpt-1002".toUTF8⟩
      let (o1, s1) := sub0.tryPush ev1
      let (o2, s2) := s1.tryPush ev2
      let (o3, s3) := s2.tryPush ev3 -- MUST refuse at 0 credits!
      let s4 := s3.grantCredits 1
      let (o4, s5) := s4.tryPush ev3 -- resumes!
      let sSat := s5.grantCredits 0xFFFFFFFFFFFFFFFF -- saturates at maxCredits (10) without overflow!
      -- Also test Tip subscription starts at highestRetained + 1 = 2001
      let tipOk := match mgr1.createSub (.address (mk32 "alice") 0x03) none 4 false with
        | .ok subTip _ => subTip.nextSeq == 2001 && subTip.credits == 4
        | _ => false
      o1.isSome && o2.isSome && o3.isNone && s3.credits == 0 && s3.delivered == 2 &&
      o4.isSome && s5.credits == 0 && s5.delivered == 3 && s5.nextSeq == 1003 &&
      sSat.credits == 10 && tipOk
    | _ => false
  ok := (← check "sub: credit backpressure, 0-credit refusal, grantCredits saturation & Tip" subFlowOk) && ok

  -- Sub frame codec round-trip
  let sfBytes := encodeSubFrame subFrameProof "proof-ckpt-bytes".toUTF8
  let sfOk := match decodeSubFrame sfBytes 0 with
    | some (ty, pl, p) => ty == subFrameProof && pl == "proof-ckpt-bytes".toUTF8 && p == sfBytes.size
    | none => false
  ok := (← check "sub: data-stream frame encode/decode round-trip" sfOk) && ok

  -- FairQueue starvation-free weighted round-robin scheduling
  -- Sub 1 (heavy, weight 1, 10 credits, 50 pending)
  -- Sub 2 (light, weight 1, 10 credits, 2 pending)
  -- Sub 3 (weighted, weight 2, 10 credits, 4 pending)
  -- Sub 4 (zero-credit, weight 1, 0 credits, 10 pending) -> MUST NOT be scheduled!
  let fq0 := FairQueue.init 100
    |>.addSubscriber 1 1 10 50
    |>.addSubscriber 2 1 10 2
    |>.addSubscriber 3 2 10 4
    |>.addSubscriber 4 1 0 10
  let mut fq := fq0
  let mut order : Array UInt64 := #[]
  for _ in [0:6] do
    match fq.dequeueNext with
    | some (_, sid, fqNext) =>
      order := order.push sid
      fq := fqNext
    | none => break
  -- Expected order:
  -- step 0: Sub 1 (w=1 -> cursor->1)
  -- step 1: Sub 2 (w=1 -> cursor->2)
  -- step 2: Sub 3 (w=2, qLeft 2->1, cursor stays 2)
  -- step 3: Sub 3 (w=2, qLeft 1->2, cursor->3)
  -- step 4: Sub 4 skipped (0 credits!) -> wraps to Sub 1 (w=1 -> cursor->1)
  -- step 5: Sub 2 (w=1 -> cursor->2)
  let fqOrderOk :=
    order.size == 6 &&
    order[0]! == 1 && order[1]! == 2 && order[2]! == 3 &&
    order[3]! == 3 && order[4]! == 1 && order[5]! == 2
  -- Grant 1 credit to Sub 4 and verify it now gets scheduled cleanly
  let fqGranted := fq.grantCredits 4 1 100
  let mut sawSub4 := false
  let mut fq2 := fqGranted
  for _ in [0:4] do
    match fq2.dequeueNext with
    | some (_, sid, fqNext) =>
      if sid == 4 then sawSub4 := true
      fq2 := fqNext
    | none => break
  ok := (← check "fairq: starvation-free weighted round-robin & credit gating" (fqOrderOk && sawSub4)) && ok
  return ok

def main : IO UInt32 := do
  let mut allOk := true
  allOk := (← testHttp3Frames) && allOk
  allOk := (← testQpackAndWebTransport) && allOk
  allOk := (← testHelloAndAgentPass) && allOk
  allOk := (← testNativeRpcAndPairRelay) && allOk
  allOk := (← testSubscriptionsAndFairQueue) && allOk
  if allOk then
    IO.println "ALL TESTS PASSED"
    return 0
  else
    IO.println "SOME TESTS FAILED"
    return 1
