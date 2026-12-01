import Net.Http2
import Net.GrpcWeb
import Sui.Store
import Sui.RpcProto
import Sui.RpcServer
import Sui.ObjectVerify
import Encoding.Hex
import Encoding.Base58
import Encoding.Base64
import Encoding.Protobuf

/-!
# Comprehensive Unit & Integration Tests for `Net.Http2`, `Sui.RpcProto`, and `Sui.RpcServer`

Exercises:
- RFC 7541 HPACK static/dynamic table, integer coding, Appendix B Huffman decoding, and response encoding
- RFC 7540 HTTP/2 cleartext (h2c) framing, preface, SETTINGS, PING, WINDOW_UPDATE, HEADERS+CONTINUATION,
  DATA, RST_STREAM, GOAWAY, unary gRPC, and server-streaming gRPC
- HTTP/1.1 parser (Content-Length & Transfer-Encoding: chunked) and gRPC-Web binary + text framing
- All 15 Sui JSON-RPC 2.0 methods over real mainnet checkpoints (`0.chk`, `342451157.chk`, `342451158.chk`)
- All 13 Sui gRPC v2 Protobuf endpoints (`LedgerService`, `StateService`,
  `TransactionExecutionService/SimulateTransaction`, `SubscriptionService/SubscribeCheckpoints`)
  including round-trip verification via `Sui.unwrapCheckpointProto`, `Sui.unwrapObjectProto`,
  `Sui.unwrapTransactionProto`, and `GrpcWeb.decodeFrames`.
-/

open Net.Http2
open Sui.RpcProto
open Sui.RpcServer

private def hasSubStr (hay needle : String) : Bool :=
  (findSubBytes hay.toUTF8 0 needle.toUTF8).isSome

private def findHeader (hdrs : Array Header) (name : String) : String :=
  match headerOf hdrs name with
  | some v => v
  | none => ""

private def findPbField (b : ByteArray) (fieldNo : Nat) (wire : Nat) : Option Protobuf.Field := Id.run do
  let mut r := Protobuf.Reader.over b 0 b.size
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => return none
    | some x =>
      if x.number == fieldNo && x.wire == wire then return some x
  return none

private def countPbField (b : ByteArray) (fieldNo : Nat) : Nat := Id.run do
  let mut r := Protobuf.Reader.over b 0 b.size
  let mut n : Nat := 0
  while true do
    let (r2, f) := Protobuf.next b r
    r := r2
    match f with
    | none => return n
    | some x =>
      if x.number == fieldNo then n := n + 1
  return n

private def pbStrField (b : ByteArray) (fieldNo : Nat) : String :=
  match findPbField b fieldNo 2 with
  | some x => String.fromUTF8! (b.extract x.off (x.off + x.len))
  | none => ""

private def pbU64Field (b : ByteArray) (fieldNo : Nat) : UInt64 :=
  match findPbField b fieldNo 0 with
  | some x => x.varint
  | none => 0

private def pbBytesField (b : ByteArray) (fieldNo : Nat) : ByteArray :=
  match findPbField b fieldNo 2 with
  | some x => b.extract x.off (x.off + x.len)
  | none => ByteArray.empty

def testHpack : IO Unit := do
  -- RFC 7541 C.1.2: integer 1337 with 5-bit prefix
  let enc1337 := hpackWriteInt ByteArray.empty 0 5 1337
  let dec1337 := match hpackReadInt enc1337 0 5 with | some (v, p) => v == 1337 && p == 3 | none => false
  -- RFC 7541 C.4.1 + C.4.2 + C.4.3 (Huffman + dynamic table)
  let r1 := Hex.decode "828684418cf1e3c2e5f23a6ba0ab90f4ff"
  let r2 := Hex.decode "828684be5886a8eb10649cbf"
  let r3 := Hex.decode "828785bf408825a849e95ba97d7f8925a849e95bb8e8b4bf"
  let (ok1, h1, d1) := (HpackDecoder.init 4096).decode r1
  let (ok2, h2, d2) := d1.decode r2
  let (ok3, h3, _) := d2.decode r3
  let okC4 := ok1 && ok2 && ok3 &&
    findHeader h1 ":method" == "GET" &&
    findHeader h1 ":authority" == "www.example.com" &&
    findHeader h2 ":authority" == "www.example.com" &&
    findHeader h2 "cache-control" == "no-cache" &&
    findHeader h3 ":scheme" == "https" &&
    findHeader h3 "custom-key" == "custom-value"
  -- Malformed Huffman padding must be rejected
  let badPad := (huffmanDecode (ByteArray.empty.push 0x18)).isNone
  -- Response encoder round-trip
  let respHdrs : Array Header := #[
    ⟨":status", "200"⟩,
    ⟨"content-type", "application/grpc"⟩,
    ⟨"access-control-allow-origin", "*"⟩,
    ⟨"grpc-status", "0"⟩,
    ⟨"x-sui-chain", "mainnet"⟩
  ]
  let encBlk := hpackEncodeHeaders respHdrs
  let (okRt, decHdrs, _) := (HpackDecoder.init 4096).decode encBlk
  let okEnc := okRt && decHdrs.size == 5 &&
    findHeader decHdrs ":status" == "200" &&
    findHeader decHdrs "content-type" == "application/grpc" &&
    findHeader decHdrs "grpc-status" == "0" &&
    findHeader decHdrs "x-sui-chain" == "mainnet"
  IO.println s!"hpack: int1337={dec1337} rfc_c4={okC4} bad_pad_rejected={badPad} encode_rt={okEnc}"

def testHttp2Framing : IO Unit := do
  -- Sans-IO H2Conn handshake: preface + SETTINGS + PING + HEADERS + DATA(gRPC)
  let mut c := H2Conn.init
  let (initOut, c1) := c.takeOutput
  c := c1
  let initOk := match decodeFrame initOut 0 with
    | some (f, _) => f.ftype == frameSettings && f.streamId == 0
    | none => false
  let pingPayload := "12345678".toUTF8
  let reqHdrs := hpackEncodeHeaders #[
    ⟨":method", "POST"⟩,
    ⟨":scheme", "http"⟩,
    ⟨":path", "/sui.rpc.v2.LedgerService/GetServiceInfo"⟩,
    ⟨":authority", "localhost:9000"⟩,
    ⟨"content-type", "application/grpc"⟩
  ]
  let clientBytes :=
    clientPreface ++
    encodeSettings #[(settingMaxFrameSize, 16384)] ++
    encodeFrame ⟨framePing, 0, 0, pingPayload⟩ ++
    encodeHeaderBlock 1 reqHdrs false 16384 ++
    encodeDataFrames 1 (grpcEncodeMessage ByteArray.empty) true 16384
  let (c2, ready, cancelled) := c.feed clientBytes
  let (ctrlOut, c3) := c2.takeOutput
  -- Verify SETTINGS ACK and PING ACK in ctrlOut
  let mut sawSettingsAck := false
  let mut sawPingAck := false
  let mut off : Nat := 0
  while true do
    match decodeFrame ctrlOut off with
    | none => break
    | some (f, nextOff) =>
      off := nextOff
      if f.ftype == frameSettings && f.flags == flagAck then sawSettingsAck := true
      if f.ftype == framePing && f.flags == flagAck && f.payload == pingPayload then sawPingAck := true
  let reqOk := ready.size == 1 && cancelled.size == 0 &&
    ready[0]!.streamId == 1 &&
    ready[0]!.pathOnly == "/sui.rpc.v2.LedgerService/GetServiceInfo" &&
    (grpcDecodeMessage ready[0]!.body).ok
  -- Send gRPC response and parse response frames back
  let respPayload := pbString 2 "mainnet" ++ pbVarint 4 42
  let c4 := c3.sendGrpcResponse 1 #[⟨"x-sui-chain", "mainnet"⟩] #[respPayload] 0 ""
  let (respOut, c5) := c4.takeOutput
  let mut respHeadersOk := false
  let mut respDataPayload := ByteArray.empty
  let mut respTrailersOk := false
  let mut hp := HpackDecoder.init 4096
  let mut roff : Nat := 0
  while true do
    match decodeFrame respOut roff with
    | none => break
    | some (f, nextOff) =>
      roff := nextOff
      if f.ftype == frameHeaders then
        let (okH, hs, hp2) := hp.decode f.payload
        hp := hp2
        if okH && (f.flags &&& flagEndStream) == 0 then
          respHeadersOk := findHeader hs ":status" == "200" && findHeader hs "content-type" == "application/grpc"
        else if okH && (f.flags &&& flagEndStream) != 0 then
          respTrailersOk := findHeader hs "grpc-status" == "0"
      else if f.ftype == frameData then
        let d := grpcDecodeMessage f.payload
        if d.ok then respDataPayload := d.payload
  -- Test streaming lifecycle + RST_STREAM cancellation
  let c6 := c5.startGrpcStream 3 #[]
  let c7 := c6.pushGrpcStreamMsg 3 (pbVarint 1 99)
  let (stOut, c8) := c7.takeOutput
  let (c9, _, canc2) := c8.feed (encodeRstStream 3 h2ErrNoError)
  let _ := c9
  let streamOk := stOut.size > 0 && canc2.size == 1 && canc2[0]! == 3
  IO.println s!"h2c: init={initOk} settings_ack={sawSettingsAck} ping_ack={sawPingAck} req={reqOk} resp_hdr={respHeadersOk} resp_data={respDataPayload == respPayload} resp_tr={respTrailersOk} stream_rst={streamOk}"

def testHttp1AndGrpcWeb : IO Unit := do
  -- HTTP/1.1 Content-Length + Chunked parse
  let raw1 := ("POST / HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: 2\r\n\r\n{}").toUTF8
  let okCl := match parseHttp1 raw1 65536 with
    | .ok req n => req.method == "POST" && req.pathOnly == "/" && req.body == "{}".toUTF8 && n == raw1.size
    | _ => false
  let raw2 := ("POST / HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n6\r\n world\r\n0\r\n\r\n").toUTF8
  let okCh := match parseHttp1 raw2 65536 with
    | .ok req n => req.body == "hello world".toUTF8 && n == raw2.size
    | _ => false
  -- gRPC-Web binary + text round-trip verified with GrpcWeb.decodeFrames
  let msg := pbString 1 "abc" ++ pbVarint 2 77
  let binResp := grpcWebEncodeResponse #[msg] 0 "" false
  let decBin := GrpcWeb.decodeFrames binResp
  let okWebBin := decBin.ok && decBin.message == msg &&
    match GrpcWeb.lookupHeader decBin.trailers "grpc-status" with
    | some st => st == "0"
    | none => false
  let txtReq := (Base64.encode (grpcEncodeMessage msg)).toUTF8
  let decTxtReq := grpcWebDecodeRequest txtReq true
  let okWebTxt := decTxtReq.ok && decTxtReq.payload == msg
  let pct := percentEncode "not found: 100% <x>"
  let okPct := pct == "not%20found:%20100%25%20%3Cx%3E"
  IO.println s!"http1/grpc-web: cl={okCl} chunked={okCh} web_bin={okWebBin} web_txt={okWebTxt} pct={okPct}"

def testRpcServerOnRealCheckpoints : IO Unit := do
  let b0 ← IO.FS.readBinFile "tests/fixtures/chk/0.chk"
  let b157 ← IO.FS.readBinFile "tests/fixtures/chk/342451157.chk"
  let b158 ← IO.FS.readBinFile "tests/fixtures/chk/342451158.chk"
  let ix0 := Sui.index b0
  let ix157 := Sui.index b157
  let ix158 := Sui.index b158
  let sm0 := Sui.Summary.parse b0 ix0.idx.summary
  let sm157 := Sui.Summary.parse b157 ix157.idx.summary
  let sm158 := Sui.Summary.parse b158 ix158.idx.summary
  let dig0B58 := Base58.encode (Sui.summaryDigest b0 sm0.span)
  let dig157B58 := Base58.encode (Sui.summaryDigest b157 sm157.span)

  -- Build store with 0.chk and 342451157.chk, then incrementally ingest 342451158.chk
  let mut st := Sui.Store.openMemory true 1024
  st ← Sui.Store.applyCheckpoint st b0 ix0.idx
  st ← Sui.Store.applyCheckpoint st b157 ix157.idx
  let mut srv ← Sui.RpcServer.fromStore st "35834a8a"
  let (ingOk, ingSeq, srv2) ← Sui.RpcServer.ingestCheckpoint srv b158
  srv := srv2
  IO.println s!"store: ingested={ingOk} seq={ingSeq} latest={srv.latestSeq} lowest={srv.lowestSeq} epoch={srv.latestEpoch} live={Sui.Store.liveCount srv.store}"

  -- Pick a real output object, real transaction, and real coin owner from the fixtures
  let sampleTxIdx := ix157.idx.txs[0]!
  let sampleObjRaw := (ix157.idx.objs[sampleTxIdx.outFirst]!).bytes b157
  let sampleObjView := match Sui.Exec.ObjectView.parse sampleObjRaw with | some v => v | none => default
  let sampleObjId := formatAddr sampleObjView.id
  let sampleObjDig := Base58.encode sampleObjView.digest
  let sampleTxDig := Base58.encode (Sui.transactionDigest b157 sampleTxIdx.data)
  let sampleEffRaw := sampleTxIdx.effects.bytes b157
  -- Find a real live SUI coin owner from srv.owned
  let mut coinOwnerAddr := ByteArray.empty
  let mut coinOwnerBal : UInt64 := 0
  for i in [0:srv.owned.entries.size] do
    let e := srv.owned.entries[i]!
    if e.alive && e.isCoin && e.coinInnerCanon == canonicalSuiType && e.coinBalance > 0 then
      coinOwnerAddr := e.owner
      coinOwnerBal := e.coinBalance
      break
  let coinOwnerHex := formatAddr coinOwnerAddr
  let hasCoinOwner := coinOwnerAddr.size == 32 && coinOwnerBal > 0

  -- ---- JSON-RPC tests (all 15 methods + batch + errors) ----
  let jChain ← handleJsonRpc srv "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"sui_getChainIdentifier\",\"params\":[]}".toUTF8
  let jLatest ← handleJsonRpc srv "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"sui_getLatestCheckpointSequenceNumber\",\"params\":[]}".toUTF8
  let jTotal ← handleJsonRpc srv "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"sui_getTotalTransactionNumbers\",\"params\":[]}".toUTF8
  let jCpSeq ← handleJsonRpc srv "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"sui_getCheckpoint\",\"params\":[\"342451157\"]}".toUTF8
  let jCpDig ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"sui_getCheckpoint\",\"params\":[" ++ Json.quote dig157B58 ++ "]}").toUTF8
  let jCps ← handleJsonRpc srv "{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"sui_getCheckpoints\",\"params\":[null,2,true]}".toUTF8
  let jObj ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"sui_getObject\",\"params\":[" ++ Json.quote sampleObjId ++ ",{\"showType\":true,\"showOwner\":true,\"showBcs\":true,\"showContent\":true,\"showPreviousTransaction\":true,\"showStorageRebate\":true}]}").toUTF8
  let jMulti ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"sui_multiGetObjects\",\"params\":[[" ++ Json.quote sampleObjId ++ ",\"0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff\"],{\"showType\":true}]}").toUTF8
  let jTx ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"sui_getTransactionBlock\",\"params\":[" ++ Json.quote sampleTxDig ++ ",{\"showInput\":true,\"showEffects\":true,\"showEvents\":true,\"showObjectChanges\":true,\"showBalanceChanges\":true}]}").toUTF8
  let jRgp ← handleJsonRpc srv "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"suix_getReferenceGasPrice\",\"params\":[]}".toUTF8
  let jBal ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"suix_getBalance\",\"params\":[" ++ Json.quote coinOwnerHex ++ ",\"0x2::sui::SUI\"]}").toUTF8
  let jAllBal ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"suix_getAllBalances\",\"params\":[" ++ Json.quote coinOwnerHex ++ "]}").toUTF8
  let jCoins ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":13,\"method\":\"suix_getCoins\",\"params\":[" ++ Json.quote coinOwnerHex ++ ",\"0x2::sui::SUI\",null,10]}").toUTF8
  let jOwned ← handleJsonRpc srv ("{\"jsonrpc\":\"2.0\",\"id\":14,\"method\":\"suix_getOwnedObjects\",\"params\":[" ++ Json.quote coinOwnerHex ++ ",{\"options\":{\"showType\":true,\"showOwner\":true}},null,10]}").toUTF8
  let jDisc ← handleJsonRpc srv "{\"jsonrpc\":\"2.0\",\"id\":15,\"method\":\"rpc.discover\",\"params\":[]}".toUTF8
  let jBatch ← handleJsonRpc srv "[{\"jsonrpc\":\"2.0\",\"id\":\"a\",\"method\":\"sui_getChainIdentifier\",\"params\":[]},{\"jsonrpc\":\"2.0\",\"id\":\"b\",\"method\":\"nope\",\"params\":[]}]".toUTF8

  let sChain := String.fromUTF8! jChain
  let sLatest := String.fromUTF8! jLatest
  let sTotal := String.fromUTF8! jTotal
  let sCpSeq := String.fromUTF8! jCpSeq
  let sCpDig := String.fromUTF8! jCpDig
  let sCps := String.fromUTF8! jCps
  let sObj := String.fromUTF8! jObj
  let sMulti := String.fromUTF8! jMulti
  let sTx := String.fromUTF8! jTx
  let sRgp := String.fromUTF8! jRgp
  let sBal := String.fromUTF8! jBal
  let sAllBal := String.fromUTF8! jAllBal
  let sCoins := String.fromUTF8! jCoins
  let sOwned := String.fromUTF8! jOwned
  let sDisc := String.fromUTF8! jDisc
  let sBatch := String.fromUTF8! jBatch

  let okJsonCore :=
    hasSubStr sChain "\"result\":\"35834a8a\"" &&
    hasSubStr sLatest "\"result\":\"342451158\"" &&
    hasSubStr sTotal (Json.quote (toString sm158.networkTotalTransactions)) &&
    hasSubStr sCpSeq dig157B58 &&
    hasSubStr sCpDig "\"sequenceNumber\":\"342451157\"" &&
    hasSubStr sCps "\"hasNextPage\":true" &&
    hasSubStr sObj sampleObjId &&
    hasSubStr sMulti "\"notExists\"" &&
    hasSubStr sTx sampleTxDig &&
    hasSubStr sTx "\"status\":\"success\"" &&
    hasSubStr sRgp "\"result\":\"" &&
    hasCoinOwner &&
    hasSubStr sBal "\"coinType\":\"0x2::sui::SUI\"" &&
    hasSubStr sAllBal "\"totalBalance\"" &&
    hasSubStr sCoins "\"coinObjectId\"" &&
    hasSubStr sOwned "\"objectId\"" &&
    hasSubStr sDisc "\"openrpc\":\"1.2.6\"" &&
    hasSubStr sBatch "\"-32601\"" == false && hasSubStr sBatch "-32601"

  -- Test sui_dryRunTransactionBlock + SimulateTransaction against a real PTB from 342451157.chk
  -- Prepare a pre-state store containing 342451157's input objects + packages
  let mut simSt := Sui.Store.openMemory false 512
  simSt ← Sui.Store.applyCheckpoint simSt b0 ix0.idx
  let mut chosenTxData := ByteArray.empty
  let mut chosenTxIdx : Nat := 0
  for ti in [0:ix157.idx.txs.size] do
    let tx := ix157.idx.txs[ti]!
    if Sui.txKind b157 tx.data == 3 || Sui.txKind b157 tx.data == 7 || Sui.txKind b157 tx.data == 8 || Sui.txKind b157 tx.data == 9 then
      -- ConsensusCommitPrologue (system tx with guaranteed deterministic execution!)
      for ii in [0:tx.inCount] do
        let raw := (ix157.idx.objs[tx.inFirst + ii]!).bytes b157
        simSt ← Sui.Store.putObjectRaw simSt raw
      chosenTxData := tx.data.bytes b157
      chosenTxIdx := ti
      break
  let simSrv ← Sui.RpcServer.fromStore simSt "35834a8a"
  let simSrv := { simSrv with latestEpoch := sm157.epoch, latestTimestampMs := sm157.timestampMs, protocolVersion := 100 }
  let jDry ← handleJsonRpc simSrv ("{\"jsonrpc\":\"2.0\",\"id\":16,\"method\":\"sui_dryRunTransactionBlock\",\"params\":[" ++ Json.quote (Base64.encode chosenTxData) ++ "]}").toUTF8
  let sDry := String.fromUTF8! jDry
  let okDryRun := chosenTxData.size > 0 && hasSubStr sDry "\"status\":\"success\"" && hasSubStr sDry "\"suggestedGasPrice\""
  let _ := chosenTxIdx

  IO.println s!"json-rpc: all_14_core={okJsonCore} dry_run={okDryRun}"

  -- ---- Sui gRPC v2 tests (all 13 methods) ----
  let gInfo ← handleGrpc srv "/sui.rpc.v2.LedgerService/GetServiceInfo" ByteArray.empty
  let okInfo := gInfo.status == 0 &&
    pbStrField gInfo.payload 1 == dig0B58 &&
    pbStrField gInfo.payload 2 == "mainnet" &&
    pbU64Field gInfo.payload 3 == sm158.epoch &&
    pbU64Field gInfo.payload 4 == 342451158 &&
    pbU64Field gInfo.payload 6 == 0 &&
    pbStrField gInfo.payload 8 == "leansui/0.3.0"

  -- GetCheckpoint with summary.bcs, signature, contents.bcs -> verify via Sui.unwrapCheckpointProto!
  let cpReq := pbVarint 1 342451157 ++ pbBytes 3 (pbFieldMask #["sequence_number", "digest", "summary.bcs", "signature", "contents.bcs"])
  let gCp ← handleGrpc srv "/sui.rpc.v2.LedgerService/GetCheckpoint" cpReq
  let cpUnwrap := Sui.unwrapCheckpointProto gCp.payload
  let okCp := gCp.status == 0 && cpUnwrap.ok &&
    cpUnwrap.summaryBcs == sm157.span.bytes b157 &&
    cpUnwrap.contentsBcs == ix157.idx.contents.bytes b157
  -- GetCheckpoint by digest
  let gCpDig ← handleGrpc srv "/sui.rpc.v2.LedgerService/GetCheckpoint" (pbString 2 dig157B58)
  let cpInner := pbBytesField gCpDig.payload 1
  let okCpDig := gCpDig.status == 0 && pbU64Field cpInner 1 == 342451157 && pbStrField cpInner 2 == dig157B58

  -- GetObject (live + versioned) -> verify via Sui.unwrapObjectProto!
  let objReq := pbString 1 sampleObjId ++ pbVarint 2 sampleObjView.version ++ pbBytes 3 (pbFieldMask #["bcs", "object_id", "version", "digest", "owner", "object_type"])
  let gObj ← handleGrpc srv "/sui.rpc.v2.LedgerService/GetObject" objReq
  let okObj := gObj.status == 0 &&
    (match Sui.unwrapObjectProto gObj.payload with | some raw => raw == sampleObjRaw | none => false) &&
    pbStrField (pbBytesField gObj.payload 1) 4 == sampleObjDig

  -- BatchGetObjects (1 found + 1 missing)
  let batchObjReq :=
    pbMsg 1 (pbString 1 sampleObjId ++ pbVarint 2 sampleObjView.version) ++
    pbMsg 1 (pbString 1 "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff") ++
    pbBytes 2 (pbFieldMask #["object_id", "version", "digest"])
  let gBatchObj ← handleGrpc srv "/sui.rpc.v2.LedgerService/BatchGetObjects" batchObjReq
  let okBatchObj := gBatchObj.status == 0 && countPbField gBatchObj.payload 1 == 2

  -- GetTransaction -> verify via Sui.unwrapTransactionProto!
  let txReq := pbString 1 sampleTxDig ++ pbBytes 2 (pbFieldMask #["digest", "checkpoint", "effects.bcs", "transaction.bcs"])
  let gTx ← handleGrpc srv "/sui.rpc.v2.LedgerService/GetTransaction" txReq
  let okTx := gTx.status == 0 &&
    match Sui.unwrapTransactionProto gTx.payload with
    | some (cpS, effB) => cpS == 342451157 && effB == sampleEffRaw
    | none => false

  -- BatchGetTransactions (1 found + 1 missing)
  let batchTxReq :=
    pbString 1 sampleTxDig ++
    pbString 1 "11111111111111111111111111111111" ++
    pbBytes 2 (pbFieldMask #["digest"])
  let gBatchTx ← handleGrpc srv "/sui.rpc.v2.LedgerService/BatchGetTransactions" batchTxReq
  let okBatchTx := gBatchTx.status == 0 && countPbField gBatchTx.payload 1 == 2

  -- GetEpoch
  let gEp ← handleGrpc srv "/sui.rpc.v2.LedgerService/GetEpoch" (pbVarint 1 sm157.epoch)
  let epInner := pbBytesField gEp.payload 1
  let okEp := gEp.status == 0 && pbU64Field epInner 1 == sm157.epoch && pbU64Field epInner 4 == 342451157

  -- StateService: ListOwnedObjects, GetBalance, ListBalances, GetCoinInfo
  let gOwned ← handleGrpc srv "/sui.rpc.v2.StateService/ListOwnedObjects"
    (pbString 1 coinOwnerHex ++ pbVarint 2 10 ++ pbBytes 4 (pbFieldMask #["object_id", "version", "object_type", "balance"]))
  let okOwned := gOwned.status == 0 && countPbField gOwned.payload 1 >= 1

  let gBal ← handleGrpc srv "/sui.rpc.v2.StateService/GetBalance"
    (pbString 1 coinOwnerHex ++ pbString 2 "0x2::sui::SUI")
  let balMsg := pbBytesField gBal.payload 1
  let okBal := gBal.status == 0 &&
    pbStrField balMsg 1 == canonicalSuiType &&
    pbU64Field balMsg 3 >= coinOwnerBal &&
    pbU64Field balMsg 5 == pbU64Field balMsg 3

  let gListBal ← handleGrpc srv "/sui.rpc.v2.StateService/ListBalances" (pbString 1 coinOwnerHex)
  let okListBal := gListBal.status == 0 && countPbField gListBal.payload 1 >= 1

  let gCoin ← handleGrpc srv "/sui.rpc.v2.StateService/GetCoinInfo" (pbString 1 "0x2::sui::SUI")
  let metaMsg := pbBytesField gCoin.payload 2
  let treasMsg := pbBytesField gCoin.payload 3
  let okCoin := gCoin.status == 0 &&
    pbStrField gCoin.payload 1 == canonicalSuiType &&
    pbU64Field metaMsg 2 == 9 &&
    pbStrField metaMsg 4 == "SUI" &&
    pbU64Field treasMsg 2 == 10000000000000000000

  -- TransactionExecutionService/SimulateTransaction
  let simReq := pbMsg 1 (pbBcs 1 "TransactionData" chosenTxData)
  let gSim ← handleGrpc simSrv "/sui.rpc.v2.TransactionExecutionService/SimulateTransaction" simReq
  let simTxMsg := pbBytesField gSim.payload 1
  let simEffMsg := pbBytesField simTxMsg 4
  let okSim := gSim.status == 0 &&
    pbU64Field gSim.payload 3 == simSrv.referenceGasPrice &&
    simEffMsg.size > 0

  -- SubscriptionService/SubscribeCheckpoints
  let gSub ← handleGrpc srv "/sui.rpc.v2.SubscriptionService/SubscribeCheckpoints"
    (pbBytes 1 (pbFieldMask #["sequence_number", "digest"]))
  let subMsgOpt ← renderSubscribeCheckpoint srv 342451158 gSub.subscribeMask
  let okSub := gSub.status == 0 && gSub.isSubscribeCheckpoints &&
    match subMsgOpt with
    | some smsg =>
      let cpSub := pbBytesField smsg 2
      pbU64Field smsg 1 == 342451158 && pbU64Field cpSub 1 == 342451158 &&
      pbStrField cpSub 2 == Base58.encode (Sui.summaryDigest b158 sm158.span)
    | none => false

  IO.println s!"grpc-v2 ledger: info={okInfo} cp={okCp} cp_dig={okCpDig} obj={okObj} batch_obj={okBatchObj} tx={okTx} batch_tx={okBatchTx} epoch={okEp}"
  IO.println s!"grpc-v2 state/exec/sub: owned={okOwned} bal={okBal} list_bal={okListBal} coin={okCoin} sim={okSim} sub={okSub}"

def main : IO Unit := do
  testHpack
  testHttp2Framing
  testHttp1AndGrpcWeb
  testRpcServerOnRealCheckpoints
