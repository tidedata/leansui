import Net.Tls13
import Net.Tls13Server
import Net.X509
import Crypto.P384
import Crypto.Ed25519
import Crypto.X25519
import Crypto.Blake2b
import Sui.FullnodeConfig
import Sui.RpcDisplay
import Sui.RpcReflection
import Move.Format

/-!
Comprehensive runnable native test suite (`leanc` + Lean 4.36.0) for Workstream D:
1. `Net.Tls13Server`: Full TLS 1.3 Server <-> `Net.Tls13` Client handshakes (Ed25519 verified X.509,
   ALPN `http/1.1`, `h2`, `zui/1`, `h3`, AES-128-GCM & ChaCha20-Poly1305, bidirectional encrypted
   record round-trip >16KB, tamper rejection, ECDSA P-256 CertificateVerify).
2. `Sui.FullnodeConfig`: `fullnode.yaml` YAML parsing, multiaddr conversion, durations, TLS config,
   default preservation, and validation rejections (bad ports, negative retention, empty paths, tabs).
3. `Sui.RpcDisplay`: Move Object Display v1/v2 templates, escaping, fallbacks, transforms,
   expansion-bomb output caps, depth caps; SuiNS normalization, idempotence, dynamic-field IDs,
   expiry, leaf parent binding, forward/reverse lookup; `SignatureVerificationService` Ed25519,
   2-of-3 MultiSig, intent binding, alias checks, and invalid scheme/intent rejection.
4. `Sui.RpcReflection`: gRPC Server Reflection v1/v1alpha `list_services`, `file_by_filename`,
   `file_containing_symbol`, health/method introspection, and `MovePackageService` compiled module
   introspection + protobuf response builders.
-/

open Tls13Server
open Sui.FullnodeConfig
open Sui.RpcDisplay
open Sui.RpcReflection

def check (name : String) (cond : Bool) : IO Bool := do
  if cond then
    IO.println s!"PASS  {name}"
    return true
  else
    IO.println s!"FAIL  {name}"
    return false

def mkBytes32 (tag : String) : ByteArray :=
  Blake2b.hash256 tag.toUTF8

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

def pairStrEq (a b : String × String) : Bool :=
  a.1 == b.1 && a.2 == b.2

def arrStrEq (a b : Array String) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then return false
  return true

def arrNatEq (a b : Array Nat) : Bool := Id.run do
  if a.size != b.size then return false
  for i in [0:a.size] do
    if a[i]! != b[i]! then return false
  return true

/-- Builds a raw Sui Ed25519 GenericSignature: `0x00 || sig(64) || pk(32)`. -/
def makeEd25519UserSig (seed digest : ByteArray) : ByteArray :=
  let pk := Ed25519.publicKey seed
  let sig := Ed25519.sign seed pk digest
  ((ByteArray.emptyWithCapacity 97).push 0) ++ sig ++ pk

/-- Builds a BCS-encoded Sui MultiSig GenericSignature (flag `0x03`) from Ed25519 signers. -/
def makeEd25519MultiSig (seeds : Array ByteArray) (weights : Array Nat) (threshold : Nat)
    (signerIndices : Array Nat) (digest : ByteArray) : ByteArray := Id.run do
  let mut out := (ByteArray.emptyWithCapacity 512).push 3
  -- sigs: Vec<CompressedSignature> (variant 0 = Ed25519, 64 bytes)
  out := pushUleb128 out signerIndices.size
  let mut bitmap : Nat := 0
  for idx in signerIndices do
    let seed := seeds[idx]!
    let pk := Ed25519.publicKey seed
    let sig := Ed25519.sign seed pk digest
    out := out.push 0 ++ sig
    bitmap := bitmap ||| (1 <<< idx)
  -- bitmap: u16 LE
  out := out.push (bitmap % 256).toUInt8
  out := out.push ((bitmap / 256) % 256).toUInt8
  -- pks: Vec<(PublicKey, u8)> (variant 0 = Ed25519, 32 bytes)
  out := pushUleb128 out seeds.size
  for i in [0:seeds.size] do
    let pk := Ed25519.publicKey seeds[i]!
    out := out.push 0 ++ pk
    out := out.push weights[i]!.toUInt8
  -- threshold: u16 LE
  out := out.push (threshold % 256).toUInt8
  out := out.push ((threshold / 256) % 256).toUInt8
  return out

/-- Builds a synthetic `Move.Format.CompiledModule` with 1 struct, 1 enum, and 1 public entry function. -/
def makeSampleMoveModule : Move.Format.CompiledModule :=
  let base := Move.Format.CompiledModule.empty 7 true 0
  let ids : Array ByteArray := #[
    "nft".toUTF8,
    "Hero".toUTF8,
    "id".toUTF8,
    "power".toUTF8,
    "Status".toUTF8,
    "Active".toUTF8,
    "Retired".toUTF8,
    "mint_hero".toUTF8
  ]
  let addr0 := Fast.zeroed 31 32 |>.push 0x42
  let modHandle : Move.Format.ModuleHandle := ⟨0, 0⟩
  let dtHero : Move.Format.DatatypeHandle := ⟨0, 1, 0x0C, #[]⟩ -- key + store
  let dtStatus : Move.Format.DatatypeHandle := ⟨0, 4, 0x07, #[]⟩ -- copy + drop + store
  let fnMint : Move.Format.FunctionHandle := ⟨0, 7, 0, 1, #[]⟩
  let sigParams : Array Move.Format.SignatureToken := #[#[⟨Move.Format.TokenTag.u64, 0, 0⟩], #[⟨Move.Format.TokenTag.address, 0, 0⟩]]
  let sigRet : Array Move.Format.SignatureToken := #[]
  let sd : Move.Format.StructDefinition := ⟨0, false, #[
    ⟨2, #[⟨Move.Format.TokenTag.address, 0, 0⟩]⟩,
    ⟨3, #[⟨Move.Format.TokenTag.u64, 0, 0⟩]⟩
  ]⟩
  let ed : Move.Format.EnumDefinition := ⟨1, #[
    ⟨5, #[]⟩,
    ⟨6, #[]⟩
  ]⟩
  let fd : Move.Format.FunctionDefinition := ⟨0, Move.Format.Visibility.publicVis, true, #[], none⟩
  { base with
    moduleHandles := #[modHandle],
    datatypeHandles := #[dtHero, dtStatus],
    functionHandles := #[fnMint],
    signatures := #[sigParams, sigRet],
    identifiers := ids,
    addressIdentifiers := #[addr0],
    structDefs := #[sd],
    enumDefs := #[ed],
    functionDefs := #[fd] }

def main : IO Unit := do
  let mut allOk := true

  -- ==========================================================================
  -- 1. TLS 1.3 Server <-> Net.Tls13 Client End-to-End Tests
  -- ==========================================================================

  let edSeed := mkBytes32 "tls-server-ed25519-seed"
  let serial := mkBytes32 "tls-server-cert-serial"
  let srvRand := mkBytes32 "tls-server-random-1"
  let srvXPriv := mkBytes32 "tls-server-x25519-priv-1"
  let cliRand := mkBytes32 "tls-client-random-1"
  let cliSid := mkBytes32 "tls-client-sid-1"
  let cliXPriv := mkBytes32 "tls-client-x25519-priv-1"
  let host := "fullnode.sui.local"

  -- 1A. Verified Ed25519 TLS 1.3 handshake (AES-128-GCM + http/1.1) + multi-record (>16KB) echo + tamper rejection
  let srv0 := ServerConn.initEd25519 host edSeed serial srvRand srvXPriv
    #["h2", "http/1.1", "zui/1", "h3"] #[suiteAes128Gcm, suiteChaCha]
  let leafDer := srv0.config.certChain[0]!
  let roots : Array X509.X509Cert :=
    match X509.parseCert leafDer with
    | .ok c => #[c]
    | .error _ => #[]
  let cli0 := Tls13.startVerified host cliRand cliSid cliXPriv roots 1700000000
  let (chWire, cli1) := Tls13.takeOut cli0
  let srv1 := srv0.feed chWire
  let (srvFlight, srv2) := srv1.takeOut
  let cli2 := Tls13.feed cli1 srvFlight
  let (cliFin, cli3) := Tls13.takeOut cli2
  let srv3 := srv2.feed cliFin
  let hs1Ok :=
    roots.size == 1 &&
    cli3.state == Tls13.stConnected &&
    srv3.state == stConnected &&
    srv3.suite == suiteAes128Gcm &&
    optStrEq srv3.selectedAlpn (some "http/1.1") &&
    srv3.clientSni == host
  allOk := (← check "tls13_verified_ed25519_aes128gcm_handshake" hs1Ok) && allOk

  -- Bidirectional application data (small + >16KB multi-record)
  let c2sMsg := "GET /sui.rpc.v2.LedgerService/GetServiceInfo HTTP/1.1\r\n\r\n".toUTF8
  let cli4 := Tls13.write cli3 c2sMsg
  let (c2sWire, cli5) := Tls13.takeOut cli4
  let srv4 := srv3.feed c2sWire
  let (gotAtSrv, srv5) := srv4.takeApp
  let mut bigPayload := ByteArray.emptyWithCapacity 20000
  for i in [0:20000] do
    bigPayload := bigPayload.push ((i * 37 + 13) % 256).toUInt8
  let srv6 := srv5.write bigPayload
  let (s2cWire, srv7) := srv6.takeOut
  let cli6 := Tls13.feed cli5 s2cWire
  let (gotAtCli, _cli7) := Tls13.takeApp cli6
  allOk := (← check "tls13_bidirectional_encrypted_records_and_multirecord" (gotAtSrv == c2sMsg && gotAtCli == bigPayload)) && allOk

  -- Tamper rejection on record layer + connection feed
  let (goodRec, _) := encryptRecord srv7.wr Tls13.ctAppData "secret-rpc-frame".toUTF8
  let tamperedRec := goodRec.set! (goodRec.size - 1) (goodRec[goodRec.size - 1]! ^^^ 0x42)
  let (decGood, _) := decryptRecord srv7.wr goodRec
  let (decTampered, _) := decryptRecord srv7.wr tamperedRec
  let srvTampered := srv7.feed tamperedRec
  let tamperOk :=
    (match decGood with | some (ct, pt) => ct == Tls13.ctAppData && pt == "secret-rpc-frame".toUTF8 | none => false) &&
    decTampered.isNone &&
    srvTampered.state == stFailed
  allOk := (← check "tls13_record_roundtrip_and_tamper_rejection" tamperOk) && allOk

  -- 1B. ALPN h2 + ChaCha20-Poly1305 handshake (verified Ed25519)
  let cliPub2 := X25519.publicKey cliXPriv
  let chH2 := buildClientHelloWithAlpn host cliRand cliSid cliPub2 #["h2", "http/1.1"] #[suiteChaCha]
  let cliH2_0 := Tls13.startWithHelloVerified chH2 cliXPriv host roots 1700000000
  let srvH2_0 := ServerConn.initEd25519 host edSeed serial srvRand srvXPriv
    #["h2", "http/1.1", "zui/1", "h3"] #[suiteChaCha, suiteAes128Gcm]
  let (chH2Wire, cliH2_1) := Tls13.takeOut cliH2_0
  let srvH2_1 := srvH2_0.feed chH2Wire
  let (srvH2Flight, srvH2_2) := srvH2_1.takeOut
  let cliH2_2 := Tls13.feed cliH2_1 srvH2Flight
  let (cliH2Fin, cliH2_3) := Tls13.takeOut cliH2_2
  let srvH2_3 := srvH2_2.feed cliH2Fin
  let h2Payload := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8
  let (h2Wire, _) := Tls13.takeOut (Tls13.write cliH2_3 h2Payload)
  let (h2Got, srvH2_4) := (srvH2_3.feed h2Wire).takeApp
  let h2Ok :=
    cliH2_3.state == Tls13.stConnected &&
    srvH2_4.state == stConnected &&
    srvH2_4.suite == suiteChaCha &&
    optStrEq srvH2_4.selectedAlpn (some "h2") &&
    h2Got == h2Payload
  allOk := (← check "tls13_alpn_h2_chacha20_handshake_and_data" h2Ok) && allOk

  -- 1C. ALPN zui/1 & h3 negotiation + ALPN mismatch rejection
  let chZui := buildClientHelloWithAlpn host cliRand cliSid cliPub2 #["zui/1", "h3"] #[suiteAes128Gcm]
  let srvZui := (ServerConn.initEd25519 host edSeed serial srvRand srvXPriv #["h2", "zui/1", "h3"] defaultCipherSuites).feed
    (Tls13.plainRecord Tls13.ctHandshake 0x0301 chZui)
  let chBadAlpn := buildClientHelloWithAlpn host cliRand cliSid cliPub2 #["spdy/3"] #[suiteAes128Gcm]
  let srvBadAlpn := (ServerConn.initEd25519 host edSeed serial srvRand srvXPriv #["h2", "http/1.1", "zui/1", "h3"] defaultCipherSuites).feed
    (Tls13.plainRecord Tls13.ctHandshake 0x0301 chBadAlpn)
  let alpnOk :=
    srvZui.state == stWaitClientFinished &&
    optStrEq srvZui.selectedAlpn (some "zui/1") &&
    srvBadAlpn.state == stFailed &&
    srvBadAlpn.err == "no_application_protocol"
  allOk := (← check "tls13_alpn_zui1_and_mismatch_rejection" alpnOk) && allOk

  -- 1D. ECDSA P-256 CertificateVerify signing & verification via P384.verifyP256DerSha256
  let p256Priv := mkBytes32 "tls-server-p256-priv-key"
  let thSample := Sha256.hash "tls13-transcript-sample".toUTF8
  let p256Ok :=
    match p256PublicKey p256Priv, (ServerKey.ecdsaP256 p256Priv).signCertVerify thSample with
    | some pub65, some derSig =>
      let content := serverCertVerifyContent thSample
      let good := P384.verifyP256DerSha256 pub65 content derSig
      let bad := !(P384.verifyP256DerSha256 pub65 (serverCertVerifyContent (Sha256.hash "tampered".toUTF8)) derSig)
      good && bad
    | _, _ => false
  allOk := (← check "tls13_p256_certificate_verify_sign_and_verify" p256Ok) && allOk

  -- ==========================================================================
  -- 2. fullnode.yaml Parser & Validator Tests
  -- ==========================================================================

  let sampleYaml :=
    "--- # sui-node fullnode.yaml\n" ++
    "db-path: '/opt/sui/db''s' # quoted path\n" ++
    "network-address: /ip4/0.0.0.0/tcp/8080/http\n" ++
    "json-rpc-address: 0.0.0.0:9000\n" ++
    "metrics-address: 127.0.0.1:9184\n" ++
    "admin-interface-port: 1337\n" ++
    "genesis:\n" ++
    "  genesis-file-location: \"/opt/sui/config/genesis.blob\"\n" ++
    "p2p-config:\n" ++
    "  listen-address: 0.0.0.0:8084\n" ++
    "  external-address: /ip4/94.130.239.8/udp/8084\n" ++
    "  seed-peers:\n" ++
    "    - address: /dns/mel-00.mainnet.sui.io/udp/8084\n" ++
    "      peer-id: d32b55bdf1737ec415df8c88b3bf91e194b59ee3127e3f38ea46fd88ba2e7849\n" ++
    "    - address: /ip6/::1/udp/8084\n" ++
    "state-archive-read-config:\n" ++
    "  - ingestion-url: https://checkpoints.mainnet.sui.io\n" ++
    "    concurrency: 5\n" ++
    "    use-for-pruning-watermark: true\n" ++
    "authority-store-pruning-config:\n" ++
    "  num-epochs-to-retain: 1\n" ++
    "  num-epochs-to-retain-for-checkpoints: 3\n" ++
    "checkpoint-executor-config:\n" ++
    "  checkpoint-execution-max-concurrency: 16\n" ++
    "  local-execution-timeout: 1m\n" ++
    "enable-index-processing: true\n" ++
    "rpc:\n" ++
    "  enable-indexing: true\n" ++
    "  grpc-timeout-ms: 30s\n" ++
    "  https-address: 0.0.0.0:9443\n" ++
    "  tls: {cert: /etc/sui/cert.pem, key: /etc/sui/key.pem}\n"

  let parsedCfg := parseFullnodeYaml sampleYaml
  let valCfg := validate parsedCfg.config
  let cfgOk :=
    parsedCfg.ok &&
    valCfg.ok &&
    parsedCfg.config.dbPath == "/opt/sui/db's" &&
    parsedCfg.config.p2pConfig.seedPeers.size == 2 &&
    optStrEq parsedCfg.config.p2pConfig.seedPeers[0]!.hostPort (some "mel-00.mainnet.sui.io:8084") &&
    optStrEq parsedCfg.config.p2pConfig.seedPeers[1]!.hostPort (some "[::1]:8084") &&
    optU64Eq parsedCfg.config.checkpointExecutorConfig.localExecutionTimeoutMs (some 60000) &&
    optU64Eq parsedCfg.config.rpc.grpcTimeoutMs (some 30000) &&
    (match valCfg.settings with
     | some s =>
       s.rpcPort == 9000 && s.metricsPort == 9184 && s.adminPort == 1337 &&
       s.p2pListenPort == 8084 && s.checkpointRetentionEpochs == 3 &&
       optU64Eq s.objectRetentionEpochs (some 1) && s.tlsEnabled && s.httpsPort == 9443 &&
       optStrEq s.tlsCertPath (some "/etc/sui/cert.pem") && optStrEq s.tlsKeyPath (some "/etc/sui/key.pem") &&
       s.enableRpcIndexing && s.enableIndexProcessing &&
       optStrEq s.archiveUrl (some "https://checkpoints.mainnet.sui.io")
     | none => false)
  allOk := (← check "fullnode_yaml_parse_and_validate" cfgOk) && allOk

  -- Rejection cases: bad port, negative retention, empty db-path, incomplete TLS, tab indent
  let badPort := validate (parseFullnodeYaml "admin-interface-port: 70000\n").config
  let badPort0 := validate (parseFullnodeYaml "json-rpc-address: 0.0.0.0:0\n").config
  let badNegRet := validate (parseFullnodeYaml "authority-store-pruning-config:\n  num-epochs-to-retain: -3\n").config
  let badEmptyDb := validate (parseFullnodeYaml "db-path: \"\"\n").config
  let badHalfTls := validate (parseFullnodeYaml "rpc:\n  tls:\n    cert: /c.pem\n").config
  let badTabs := parseFullnodeYaml "genesis:\n\tgenesis-file-location: /g.blob\n"
  let emptyYaml := parseFullnodeYaml "# comment only\n\n"
  let rejectOk :=
    !badPort.ok && !badPort0.ok && !badNegRet.ok && !badEmptyDb.ok &&
    !badHalfTls.ok && !badTabs.ok && emptyYaml.ok && (validate emptyYaml.config).ok
  allOk := (← check "fullnode_yaml_rejects_invalid_and_preserves_defaults" rejectOk) && allOk

  -- ==========================================================================
  -- 3. Move Object Display v1/v2, SuiNS & SignatureVerificationService Tests
  -- ==========================================================================

  let objFields : Array (String × String) := #[
    ("name", "Sui Hero"),
    ("meta.author", "alice"),
    ("meta.url", "https://sui.io/hero/1"),
    ("level", "42"),
    ("big", "0123456789abcdef0123456789abcdef")
  ]
  let tmpls : Array (String × String) := #[
    ("title", "{{Hero}} {name} by {meta.author:upper}"),
    ("link", "{missing_url | meta.url}?q={name:url}"),
    ("hex_lvl", "{level:hex}"),
    ("bad_field", "{does_not_exist}")
  ]
  let disp := renderDisplay tmpls objFields DisplayLimits.default
  let bombLim : DisplayLimits := { DisplayLimits.default with maxOutputSize := 48 }
  let bombRes := renderTemplate "{big}{big}" objFields bombLim
  let depthLim : DisplayLimits := { DisplayLimits.default with maxDepth := 2 }
  let depthRes := parseTemplate "{a.b.c}" depthLim
  let dupDisp := renderDisplay #[("k", "{name}"), ("k", "{level}")] objFields DisplayLimits.default
  let dispObjId := displayObjectId (Fast.zeroed 32 32)
  let displayOk :=
    disp.wholeError.isNone &&
    disp.rendered.size == 3 &&
    disp.errors.size == 1 &&
    pairStrEq disp.rendered[0]! ("title", "{Hero} Sui Hero by ALICE") &&
    pairStrEq disp.rendered[1]! ("link", "https://sui.io/hero/1?q=Sui%20Hero") &&
    pairStrEq disp.rendered[2]! ("hex_lvl", "3432") &&
    !bombRes.ok && bombRes.value.utf8ByteSize <= bombLim.maxOutputSize &&
    !depthRes.ok &&
    dupDisp.wholeError.isSome &&
    dispObjId.size == 32
  allOk := (← check "move_display_v1_v2_escaping_transforms_and_bomb_caps" displayOk) && allOk

  -- SuiNS normalization, idempotence, invalid rejection, deterministic ID, expiry, leaf & reverse lookup
  let n1 := normalizeName "@Alice"
  let n2 := normalizeName "SUB@Alice"
  let n3 := normalizeName "a*b*SUI"
  let idemOk :=
    optStrEq n1 (some "alice.sui") &&
    optStrEq (normalizeName "alice.sui") n1 &&
    optStrEq n2 (some "sub.alice.sui") &&
    optStrEq (normalizeName "sub.alice.sui") n2 &&
    optStrEq n3 (some "a.b.sui") &&
    optStrEq (normalizeName "a.b.sui") n3 &&
    (normalizeName "").isNone &&
    (normalizeName "sui").isNone &&
    (normalizeName "-bad.sui").isNone &&
    (normalizeName "bad-.sui").isNone &&
    (normalizeName "bad_name.sui").isNone &&
    (normalizeName "a.b*sui").isNone &&
    (normalizeName "@a@b").isNone &&
    (normalizeName "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa.sui").isNone
  allOk := (← check "suins_normalization_idempotence_and_validation" idemOk) && allOk

  let suinsCfg := SuinsConfig.mainnet
  let aliceAddr := mkBytes32 "alice-sui-address"
  let bobAddr := mkBytes32 "bob-sui-address"
  let nftAlice := mkBytes32 "alice-suins-nft"
  let idAt := suinsCfg.domainFieldId "@Alice"
  let idDot := suinsCfg.domainFieldId "ALICE.SUI"
  let reg0 := SuinsRegistry.empty
  let reg1 := match reg0.register suinsCfg "@alice" nftAlice 2000 (some aliceAddr) #[("avatar", "ipfs://1")] true with
    | some r => r | none => reg0
  let reg2 := match reg1.register suinsCfg "sub.alice.sui" nftAlice 0 (some bobAddr) #[] false with
    | some r => r | none => reg1
  let reg3 := match reg2.register suinsCfg "spoof.sui" (mkBytes32 "spoof-nft") 5000 (some bobAddr) #[] false with
    | some r => r | none => reg2
  -- Manually inject a spoofed reverse record for bobAddr pointing to alice.sui (target mismatch)
  let reg4 : SuinsRegistry := { reg3 with reverseEntries := reg3.reverseEntries.push (suinsCfg.reverseFieldId bobAddr, "alice.sui") }
  let fwdLive := match lookupName reg4 suinsCfg "@ALICE" 1500 with | .ok r => r.name == "alice.sui" && optBytesEq r.targetAddress (some aliceAddr) | _ => false
  let fwdEqExp := match lookupName reg4 suinsCfg "alice.sui" 2000 with | .expired => true | _ => false
  let fwdPastExp := match lookupName reg4 suinsCfg "alice.sui" 2500 with | .expired => true | _ => false
  let leafLive := match lookupName reg4 suinsCfg "sub@alice" 1500 with | .ok r => r.name == "sub.alice.sui" && optBytesEq r.targetAddress (some bobAddr) | _ => false
  let leafParentExp := match lookupName reg4 suinsCfg "sub.alice.sui" 2000 with | .expired => true | _ => false
  let revOk := match reverseLookupName reg4 suinsCfg aliceAddr 1500 with | .ok r => r.name == "alice.sui" && (encodeNameRecordProto r).size > 0 | _ => false
  let revExp := match reverseLookupName reg4 suinsCfg aliceAddr 2000 with | .expired => true | _ => false
  let revSpoof := match reverseLookupName reg4 suinsCfg bobAddr 1500 with | .notFound => true | _ => false
  let suinsOk :=
    optBytesEq idAt idDot && (match idAt with | some b => b.size == 32 | none => false) &&
    fwdLive && fwdEqExp && fwdPastExp && leafLive && leafParentExp && revOk && revExp && revSpoof
  allOk := (← check "suins_dfid_expiry_leaf_and_reverse_lookup" suinsOk) && allOk

  -- SignatureVerificationService: Ed25519 PersonalMessage, Multisig 2-of-3, aliases, invalid intent/scheme
  let sigEnv : Sui.UserSig.Env := ⟨0, Sui.UserSig.Flags.none, false, default, true⟩
  let pmBcs := personalMessageBcs "Sign in to Sui dApp".toUTF8
  let pmDigest := match signingDigest .personalMessage pmBcs with | some d => d | none => ByteArray.empty
  let sk1 := mkBytes32 "sig-svc-ed25519-1"
  let sk2 := mkBytes32 "sig-svc-ed25519-2"
  let sk3 := mkBytes32 "sig-svc-ed25519-3"
  let pk1 := Ed25519.publicKey sk1
  let addr1 := Sui.UserSig.addressOf 0 pk1
  let edSig := makeEd25519UserSig sk1 pmDigest
  let rEdOk := verifySignatureRpc sigEnv ⟨.personalMessage, pmBcs, edSig, some addr1, false, #[]⟩
  let rWrongIntent := verifySignatureRpc sigEnv ⟨.transactionData, pmBcs, edSig, some addr1, false, #[]⟩
  let rBadIntent := verifySignatureRpc sigEnv ⟨.unknown 9, pmBcs, edSig, some addr1, false, #[]⟩
  let rBadScheme := verifySignatureRpc sigEnv ⟨.personalMessage, pmBcs, ((ByteArray.emptyWithCapacity 1).push 4) ++ edSig, none, false, #[]⟩
  let rWrongAddr := verifySignatureRpc sigEnv ⟨.personalMessage, pmBcs, edSig, some aliceAddr, false, #[]⟩
  let rAliasOk := verifySignatureRpc sigEnv ⟨.personalMessage, pmBcs, edSig, some aliceAddr, true, #[aliceAddr, addr1]⟩
  let msSigGood := makeEd25519MultiSig #[sk1, sk2, sk3] #[1, 1, 1] 2 #[0, 2] pmDigest
  let msSigLow := makeEd25519MultiSig #[sk1, sk2, sk3] #[1, 1, 1] 2 #[0] pmDigest
  let rMsOk := verifySignatureRpc sigEnv ⟨.personalMessage, pmBcs, msSigGood, none, false, #[]⟩
  let rMsLow := verifySignatureRpc sigEnv ⟨.personalMessage, pmBcs, msSigLow, none, false, #[]⟩
  let sigSvcOk :=
    rEdOk.isValid && optBytesEq rEdOk.derivedAddress (some addr1) &&
    (encodeVerifySignatureResponseProto rEdOk).size > 0 &&
    !rWrongIntent.isValid && !rBadIntent.isValid && !rBadScheme.isValid &&
    !rWrongAddr.isValid && rAliasOk.isValid && rAliasOk.addressAliasesChecked &&
    rMsOk.isValid && !rMsLow.isValid
  allOk := (← check "signature_verification_service_ed25519_multisig_and_rejections" sigSvcOk) && allOk

  -- ==========================================================================
  -- 4. gRPC Server Reflection v1/v1alpha & MovePackageService Tests
  -- ==========================================================================

  let regV1 := buildRegistry .v1
  let regAlpha := buildRegistry .v1alpha
  let listReqBytes := encodeReflectionRequest ⟨"fullnode.sui.local", .listServices ""⟩
  let listResp := handleReflectionRequest regV1 listReqBytes
  let listWire := encodeReflectionResponse listResp
  let listDecOk :=
    match decodeReflectionResponse listWire with
    | some dec =>
      match dec.kind with
      | .listServicesResponse svcs =>
        dec.validHost == "fullnode.sui.local" &&
        svcs.size == 9 &&
        svcs[0]! == "sui.rpc.v2.LedgerService" &&
        svcs[6]! == "sui.rpc.v2.SignatureVerificationService" &&
        svcs[8]! == "grpc.reflection.v1.ServerReflection"
      | _ => false
    | none => false
  let symReqBytes := encodeReflectionRequest ⟨"", .fileContainingSymbol "sui.rpc.v2.NameService.LookupName"⟩
  let symResp := handleReflectionRequest regV1 symReqBytes
  let symWire := encodeReflectionResponse symResp
  let symDecOk :=
    symResp.grpcStatus == grpcOk &&
    (match decodeReflectionResponse symWire with
     | some dec =>
       match dec.kind with
       | .fileDescriptorResponse descs => descs.size == 1 && descs[0]!.size > 20
       | _ => false
     | none => false)
  let fileReqBytes := encodeReflectionRequest ⟨"", .fileByFilename "sui/rpc/v2/move_package_service.proto"⟩
  let fileResp := handleReflectionRequest regV1 fileReqBytes
  let missSymResp := handleReflectionRequest regV1 (encodeReflectionRequest ⟨"", .fileContainingSymbol "nope.Unknown"⟩)
  let extResp := handleReflectionRequest regV1 (encodeReflectionRequest ⟨"", .fileContainingExtension (((ByteArray.emptyWithCapacity 2).push 1).push 2)⟩)
  let emptyResp := handleReflectionRequest regV1 ByteArray.empty
  let alphaSymResp := handleReflectionRequest regAlpha (encodeReflectionRequest ⟨"", .fileContainingSymbol "grpc.reflection.v1alpha.ServerReflection"⟩)
  let reflOk :=
    listDecOk && symDecOk &&
    fileResp.grpcStatus == grpcOk &&
    missSymResp.grpcStatus == grpcNotFound &&
    extResp.grpcStatus == grpcNotFound &&
    emptyResp.grpcStatus == grpcInvalidArgument &&
    alphaSymResp.grpcStatus == grpcOk &&
    regV1.methodExists "/sui.rpc.v2.LedgerService/GetServiceInfo" &&
    regV1.methodExists "/sui.rpc.v2.SignatureVerificationService/VerifySignature" &&
    !(regV1.methodExists "/sui.rpc.v2.LedgerService/NoSuchMethod") &&
    regV1.healthRegistered "" &&
    regV1.healthRegistered "sui.rpc.v2.StateService" &&
    !(regV1.healthRegistered "grpc.health.v1.Health")
  allOk := (← check "grpc_reflection_v1_v1alpha_and_health" reflOk) && allOk

  -- MovePackageService introspection
  let sampleMod := makeSampleMoveModule
  let pkgInfo := introspectPackageModules "0x42" "0x42" 1 #[sampleMod]
  let movePkgOk :=
    match findDatatype pkgInfo "nft" "Hero", findDatatype pkgInfo "nft" "Status", findFunction pkgInfo "nft" "mint_hero" with
    | some heroDt, some statusDt, some mintFn =>
      heroDt.kind == 1 && arrStrEq heroDt.fieldNames #["id", "power"] && arrNatEq heroDt.abilities #[3, 4] &&
      statusDt.kind == 2 && arrStrEq statusDt.variantNames #["Active", "Retired"] &&
      mintFn.isEntry && mintFn.paramCount == 2 && mintFn.returnCount == 0 &&
      (encodeGetPackageResponse pkgInfo).size > 40 &&
      (encodeGetDatatypeResponse heroDt).size > 20 &&
      (encodeGetFunctionResponse mintFn).size > 10 &&
      (encodeListPackageVersionsResponse "0x42" #[("0x42", 1), ("0x43", 2)]).size > 15
    | _, _, _ => false
  allOk := (← check "move_package_service_introspection_and_proto" movePkgOk) && allOk

  if allOk then
    IO.println "ALL_PASS zui_tls_display"
  else
    IO.println "SOME_FAILED zui_tls_display"
    IO.Process.exit 1
