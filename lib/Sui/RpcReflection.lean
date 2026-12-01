import Fast
import Encoding.Protobuf
import Sui.RpcProto
import Move.Format

/-!
# gRPC Server Reflection v1/v1alpha & `MovePackageService` Introspection (`Sui.RpcReflection`)

Pure-Lean 4 implementation matching `zui/src/serve/reflection.zig` and `sui.rpc.v2.MovePackageService`:

1. **gRPC Server Reflection (`grpc.reflection.v1.ServerReflection` & `v1alpha`)**:
   - Complete protobuf request/response codec (`list_services`, `file_by_filename`,
     `file_containing_symbol`, `file_containing_extension`, `all_extension_numbers_of_type`).
   - Built-in `google.protobuf.FileDescriptorProto` registry for all 7 `sui.rpc.v2.*` services
     (`LedgerService`, `StateService`, `TransactionExecutionService`, `SubscriptionService`,
     `MovePackageService`, `NameService`, `SignatureVerificationService`), plus
     `grpc.health.v1.Health` and `grpc.reflection.{v1,v1alpha}.ServerReflection`.
   - Service/method symbol indexing (`file_containing_symbol`, `methodExists`, `healthRegistered`).
2. **`MovePackageService` Introspection Builders**:
   - Introspects compiled Move modules (`Move.Format.CompiledModule`) into structured package,
     module, datatype (struct/enum), and function descriptors.
   - Encodes `GetPackageResponse`, `GetDatatypeResponse`, `GetFunctionResponse`, and
     `ListPackageVersionsResponse` protobuf messages.
-/

namespace Sui
namespace RpcReflection

open Sui.RpcProto

-- ============================================================================
-- gRPC Status Codes (subset used by reflection & health)
-- ============================================================================

def grpcOk : Nat := 0
def grpcInvalidArgument : Nat := 3
def grpcNotFound : Nat := 5
def grpcUnimplemented : Nat := 12

def v1Path : String := "/grpc.reflection.v1.ServerReflection/ServerReflectionInfo"
def v1alphaPath : String := "/grpc.reflection.v1alpha.ServerReflection/ServerReflectionInfo"

inductive ReflectionVersion where
  | v1
  | v1alpha
  deriving Inhabited, BEq

-- ============================================================================
-- Protobuf FileDescriptorProto Builder & Service Specs
-- ============================================================================

structure MethodSpec where
  name : String
  inputType : String
  outputType : String
  serverStreaming : Bool
  clientStreaming : Bool
  deriving Inhabited

structure ServiceSpec where
  fileName : String
  pkg : String
  serviceName : String
  methods : Array MethodSpec
  messages : Array String
  deriving Inhabited

def ServiceSpec.qualifiedName (s : ServiceSpec) : String :=
  if s.pkg == "" then s.serviceName else s.pkg ++ "." ++ s.serviceName

/-- Total protobuf varint encoder (zero `while`, identical wire output to `RpcProto.pushVarint`). -/
def pbPushVarintTotal (b : ByteArray) (v0 : UInt64) : ByteArray := Id.run do
  let mut out := b
  let mut v := v0
  for _ in [0:10] do
    let byte := (v &&& 0x7f).toUInt8
    v := v >>> 7
    if v == 0 then
      out := out.push byte
      break
    else
      out := out.push (byte ||| 0x80)
  return out

def pbBoolTotal (fieldNo : Nat) (val : Bool) : ByteArray :=
  let k := (fieldNo.toUInt64 <<< 3) ||| 0
  pbPushVarintTotal (pbPushVarintTotal (ByteArray.emptyWithCapacity 12) k) (if val then 1 else 0)

def pbBytesTotal (fieldNo : Nat) (val : ByteArray) : ByteArray :=
  let k := (fieldNo.toUInt64 <<< 3) ||| 2
  pbPushVarintTotal (pbPushVarintTotal (ByteArray.emptyWithCapacity (12 + val.size)) k) val.size.toUInt64 ++ val

def pbStringTotal (fieldNo : Nat) (s : String) : ByteArray :=
  pbBytesTotal fieldNo s.toUTF8

/-- Encodes a `google.protobuf.FileDescriptorProto` for `spec`:
- `name = 1`, `package = 2`, `message_type = 4` (`DescriptorProto { name = 1 }`),
- `service = 6` (`ServiceDescriptorProto { name = 1; method = 2 }`),
- `syntax = 12` (`"proto3"`). -/
def encodeFileDescriptorProto (spec : ServiceSpec) : ByteArray := Id.run do
  let mut out := pbStringTotal 1 spec.fileName ++ pbStringTotal 2 spec.pkg
  for msgName in spec.messages do
    out := out ++ pbBytesTotal 4 (pbStringTotal 1 msgName)
  let mut svcBody := pbStringTotal 1 spec.serviceName
  for m in spec.methods do
    let mut mBody :=
      pbStringTotal 1 m.name ++
      pbStringTotal 2 m.inputType ++
      pbStringTotal 3 m.outputType
    if m.clientStreaming then
      mBody := mBody ++ pbBoolTotal 5 true
    if m.serverStreaming then
      mBody := mBody ++ pbBoolTotal 6 true
    svcBody := svcBody ++ pbBytesTotal 2 mBody
  out := out ++ pbBytesTotal 6 svcBody ++ pbStringTotal 12 "proto3"
  return out

/-- All 7 canonical `sui.rpc.v2.*` service specifications. -/
def suiV2Services : Array ServiceSpec := #[
  { fileName := "sui/rpc/v2/ledger_service.proto",
    pkg := "sui.rpc.v2",
    serviceName := "LedgerService",
    methods := #[
      ⟨"GetServiceInfo", ".sui.rpc.v2.GetServiceInfoRequest", ".sui.rpc.v2.GetServiceInfoResponse", false, false⟩,
      ⟨"GetObject", ".sui.rpc.v2.GetObjectRequest", ".sui.rpc.v2.GetObjectResponse", false, false⟩,
      ⟨"BatchGetObjects", ".sui.rpc.v2.BatchGetObjectsRequest", ".sui.rpc.v2.BatchGetObjectsResponse", false, false⟩,
      ⟨"GetTransaction", ".sui.rpc.v2.GetTransactionRequest", ".sui.rpc.v2.GetTransactionResponse", false, false⟩,
      ⟨"BatchGetTransactions", ".sui.rpc.v2.BatchGetTransactionsRequest", ".sui.rpc.v2.BatchGetTransactionsResponse", false, false⟩,
      ⟨"GetCheckpoint", ".sui.rpc.v2.GetCheckpointRequest", ".sui.rpc.v2.GetCheckpointResponse", false, false⟩,
      ⟨"GetEpoch", ".sui.rpc.v2.GetEpochRequest", ".sui.rpc.v2.GetEpochResponse", false, false⟩
    ],
    messages := #[
      "GetServiceInfoRequest", "GetServiceInfoResponse",
      "GetObjectRequest", "GetObjectResponse",
      "BatchGetObjectsRequest", "BatchGetObjectsResponse",
      "GetTransactionRequest", "GetTransactionResponse",
      "BatchGetTransactionsRequest", "BatchGetTransactionsResponse",
      "GetCheckpointRequest", "GetCheckpointResponse",
      "GetEpochRequest", "GetEpochResponse"
    ] },
  { fileName := "sui/rpc/v2/state_service.proto",
    pkg := "sui.rpc.v2",
    serviceName := "StateService",
    methods := #[
      ⟨"ListDynamicFields", ".sui.rpc.v2.ListDynamicFieldsRequest", ".sui.rpc.v2.ListDynamicFieldsResponse", false, false⟩,
      ⟨"ListOwnedObjects", ".sui.rpc.v2.ListOwnedObjectsRequest", ".sui.rpc.v2.ListOwnedObjectsResponse", false, false⟩,
      ⟨"GetCoinInfo", ".sui.rpc.v2.GetCoinInfoRequest", ".sui.rpc.v2.GetCoinInfoResponse", false, false⟩,
      ⟨"GetBalance", ".sui.rpc.v2.GetBalanceRequest", ".sui.rpc.v2.GetBalanceResponse", false, false⟩,
      ⟨"ListBalances", ".sui.rpc.v2.ListBalancesRequest", ".sui.rpc.v2.ListBalancesResponse", false, false⟩
    ],
    messages := #[
      "ListDynamicFieldsRequest", "ListDynamicFieldsResponse",
      "ListOwnedObjectsRequest", "ListOwnedObjectsResponse",
      "GetCoinInfoRequest", "GetCoinInfoResponse",
      "GetBalanceRequest", "GetBalanceResponse",
      "ListBalancesRequest", "ListBalancesResponse"
    ] },
  { fileName := "sui/rpc/v2/transaction_execution_service.proto",
    pkg := "sui.rpc.v2",
    serviceName := "TransactionExecutionService",
    methods := #[
      ⟨"ExecuteTransaction", ".sui.rpc.v2.ExecuteTransactionRequest", ".sui.rpc.v2.ExecuteTransactionResponse", false, false⟩,
      ⟨"SimulateTransaction", ".sui.rpc.v2.SimulateTransactionRequest", ".sui.rpc.v2.SimulateTransactionResponse", false, false⟩
    ],
    messages := #[
      "ExecuteTransactionRequest", "ExecuteTransactionResponse",
      "SimulateTransactionRequest", "SimulateTransactionResponse"
    ] },
  { fileName := "sui/rpc/v2/subscription_service.proto",
    pkg := "sui.rpc.v2",
    serviceName := "SubscriptionService",
    methods := #[
      ⟨"SubscribeCheckpoints", ".sui.rpc.v2.SubscribeCheckpointsRequest", ".sui.rpc.v2.SubscribeCheckpointsResponse", true, false⟩
    ],
    messages := #["SubscribeCheckpointsRequest", "SubscribeCheckpointsResponse"] },
  { fileName := "sui/rpc/v2/move_package_service.proto",
    pkg := "sui.rpc.v2",
    serviceName := "MovePackageService",
    methods := #[
      ⟨"GetPackage", ".sui.rpc.v2.GetPackageRequest", ".sui.rpc.v2.GetPackageResponse", false, false⟩,
      ⟨"GetDatatype", ".sui.rpc.v2.GetDatatypeRequest", ".sui.rpc.v2.GetDatatypeResponse", false, false⟩,
      ⟨"GetFunction", ".sui.rpc.v2.GetFunctionRequest", ".sui.rpc.v2.GetFunctionResponse", false, false⟩,
      ⟨"ListPackageVersions", ".sui.rpc.v2.ListPackageVersionsRequest", ".sui.rpc.v2.ListPackageVersionsResponse", false, false⟩
    ],
    messages := #[
      "GetPackageRequest", "GetPackageResponse",
      "GetDatatypeRequest", "GetDatatypeResponse",
      "GetFunctionRequest", "GetFunctionResponse",
      "ListPackageVersionsRequest", "ListPackageVersionsResponse"
    ] },
  { fileName := "sui/rpc/v2/name_service.proto",
    pkg := "sui.rpc.v2",
    serviceName := "NameService",
    methods := #[
      ⟨"LookupName", ".sui.rpc.v2.LookupNameRequest", ".sui.rpc.v2.LookupNameResponse", false, false⟩,
      ⟨"ReverseLookupName", ".sui.rpc.v2.ReverseLookupNameRequest", ".sui.rpc.v2.ReverseLookupNameResponse", false, false⟩
    ],
    messages := #[
      "LookupNameRequest", "LookupNameResponse",
      "ReverseLookupNameRequest", "ReverseLookupNameResponse",
      "NameRecord"
    ] },
  { fileName := "sui/rpc/v2/signature_verification_service.proto",
    pkg := "sui.rpc.v2",
    serviceName := "SignatureVerificationService",
    methods := #[
      ⟨"VerifySignature", ".sui.rpc.v2.VerifySignatureRequest", ".sui.rpc.v2.VerifySignatureResponse", false, false⟩
    ],
    messages := #["VerifySignatureRequest", "VerifySignatureResponse"] }
]

def healthServiceSpec : ServiceSpec :=
  { fileName := "grpc/health/v1/health.proto",
    pkg := "grpc.health.v1",
    serviceName := "Health",
    methods := #[
      ⟨"Check", ".grpc.health.v1.HealthCheckRequest", ".grpc.health.v1.HealthCheckResponse", false, false⟩,
      ⟨"Watch", ".grpc.health.v1.HealthCheckRequest", ".grpc.health.v1.HealthCheckResponse", true, false⟩
    ],
    messages := #["HealthCheckRequest", "HealthCheckResponse"] }

def reflectionServiceSpec (v : ReflectionVersion) : ServiceSpec :=
  match v with
  | .v1 =>
    { fileName := "grpc/reflection/v1/reflection.proto",
      pkg := "grpc.reflection.v1",
      serviceName := "ServerReflection",
      methods := #[
        ⟨"ServerReflectionInfo", ".grpc.reflection.v1.ServerReflectionRequest", ".grpc.reflection.v1.ServerReflectionResponse", true, true⟩
      ],
      messages := #["ServerReflectionRequest", "ServerReflectionResponse"] }
  | .v1alpha =>
    { fileName := "grpc/reflection/v1alpha/reflection.proto",
      pkg := "grpc.reflection.v1alpha",
      serviceName := "ServerReflection",
      methods := #[
        ⟨"ServerReflectionInfo", ".grpc.reflection.v1alpha.ServerReflectionRequest", ".grpc.reflection.v1alpha.ServerReflectionResponse", true, true⟩
      ],
      messages := #["ServerReflectionRequest", "ServerReflectionResponse"] }

/-- Fully-qualified names of all 7 `sui.rpc.v2.*` services. -/
def suiV2ServiceNames : Array String :=
  #[ "sui.rpc.v2.LedgerService",
     "sui.rpc.v2.StateService",
     "sui.rpc.v2.TransactionExecutionService",
     "sui.rpc.v2.SubscriptionService",
     "sui.rpc.v2.MovePackageService",
     "sui.rpc.v2.NameService",
     "sui.rpc.v2.SignatureVerificationService" ]

-- ============================================================================
-- Reflection Descriptor Registry
-- ============================================================================

structure ReflectionRegistry where
  version : ReflectionVersion
  files : Array (String × ByteArray)
  services : Array String
  symbolToFile : Array (String × Nat)
  deriving Inhabited

/-- Builds a reflection registry from an array of `ServiceSpec`s. -/
def buildRegistryFromSpecs (v : ReflectionVersion) (specs : Array ServiceSpec) : ReflectionRegistry := Id.run do
  let mut files : Array (String × ByteArray) := Array.emptyWithCapacity specs.size
  let mut services : Array String := Array.emptyWithCapacity specs.size
  let mut syms : Array (String × Nat) := Array.emptyWithCapacity (specs.size * 8)
  for spec in specs do
    let fi := files.size
    let fdBytes := encodeFileDescriptorProto spec
    files := files.push (spec.fileName, fdBytes)
    let qSvc := spec.qualifiedName
    services := services.push qSvc
    syms := syms.push (qSvc, fi)
    for m in spec.methods do
      syms := syms.push (qSvc ++ "." ++ m.name, fi)
    for msg in spec.messages do
      let qMsg := if spec.pkg == "" then msg else spec.pkg ++ "." ++ msg
      syms := syms.push (qMsg, fi)
  return ⟨v, files, services, syms⟩

/-- Builds the standard Sui fullnode gRPC reflection registry (`v1` or `v1alpha`). -/
def buildRegistry (v : ReflectionVersion) : ReflectionRegistry :=
  let specs := (suiV2Services.push healthServiceSpec).push (reflectionServiceSpec v)
  buildRegistryFromSpecs v specs

def ReflectionRegistry.listServices (reg : ReflectionRegistry) : Array String :=
  reg.services

def ReflectionRegistry.findFileByName (reg : ReflectionRegistry) (fileName : String) : Option ByteArray := Id.run do
  for f in reg.files do
    if f.1 == fileName then
      return some f.2
  return none

def ReflectionRegistry.findFileIndexBySymbol (reg : ReflectionRegistry) (symbol : String) : Option Nat := Id.run do
  for entry in reg.symbolToFile do
    if entry.1 == symbol then
      return some entry.2
  return none

def ReflectionRegistry.findFileContainingSymbol (reg : ReflectionRegistry) (symbol : String) : Option ByteArray :=
  match reg.findFileIndexBySymbol symbol with
  | none => none
  | some fi =>
    if fi < reg.files.size then some reg.files[fi]!.2 else none

/-- Checks whether a gRPC path `/pkg.Service/Method` corresponds to a registered method symbol. -/
def ReflectionRegistry.methodExists (reg : ReflectionRegistry) (grpcPath : String) : Bool := Id.run do
  let b := grpcPath.toUTF8
  if b.size < 4 || b[0]! != 47 then
    return false
  let mut lastSlash : Nat := 0
  for i in [1:b.size] do
    if b[i]! == 47 then
      lastSlash := i
  if lastSlash == 0 || lastSlash + 1 >= b.size then
    return false
  let mut symBytes := b.extract 1 b.size
  symBytes := symBytes.set! (lastSlash - 1) 46
  return (reg.findFileIndexBySymbol (String.fromUTF8! symBytes)).isSome

/-- Matches `zui/src/serve/reflection.zig` `healthRegistered`: `""` is registered,
`grpc.health.v1.Health` itself is excluded, and every other registered service is served. -/
def ReflectionRegistry.healthRegistered (reg : ReflectionRegistry) (serviceName : String) : Bool := Id.run do
  if serviceName == "" then
    return true
  if serviceName == "grpc.health.v1.Health" then
    return false
  for s in reg.services do
    if s == serviceName then
      return true
  return false

-- ============================================================================
-- gRPC ServerReflection Request & Response Protobuf Codec
-- ============================================================================

inductive ReflectionReqKind where
  | none
  | fileByFilename (name : String)
  | fileContainingSymbol (symbol : String)
  | fileContainingExtension (rawExt : ByteArray)
  | allExtensionNumbersOfType (typeName : String)
  | listServices (filter : String)
  deriving Inhabited

structure ReflectionRequest where
  host : String
  kind : ReflectionReqKind
  deriving Inhabited

/-- Encodes a `ServerReflectionRequest` (shared wire format for `v1` and `v1alpha`). -/
def encodeReflectionRequest (req : ReflectionRequest) : ByteArray :=
  let hostPart := if req.host != "" then pbStringTotal 1 req.host else ByteArray.empty
  let bodyPart :=
    match req.kind with
    | .none => ByteArray.empty
    | .fileByFilename name => pbStringTotal 3 name
    | .fileContainingSymbol sym => pbStringTotal 4 sym
    | .fileContainingExtension raw => pbBytesTotal 5 raw
    | .allExtensionNumbersOfType typ => pbStringTotal 6 typ
    | .listServices filt => pbStringTotal 7 filt
  hostPart ++ bodyPart

/-- Total protobuf varint decoder (up to 10 bytes, zero `partial` / `while`). -/
def pbReadVarint (b : ByteArray) (pos stop : Nat) : Option (UInt64 × Nat) := Id.run do
  let mut v : UInt64 := 0
  let mut shift : Nat := 0
  let mut p := pos
  for _ in [0:10] do
    if p >= stop then
      return none
    let x := b[p]!
    p := p + 1
    if shift == 63 && x > 1 then
      return none
    v := v ||| ((x &&& 0x7f).toUInt64 <<< shift.toUInt64)
    if x < 0x80 then
      return some (v, p)
    shift := shift + 7
  return none

/-- Decodes one protobuf field (`number`, `wire`, `varint`, `off`, `len`, `nextPos`), total. -/
def pbReadField (b : ByteArray) (pos stop : Nat) : Option (Nat × Nat × UInt64 × Nat × Nat × Nat) :=
  match pbReadVarint b pos stop with
  | none => none
  | some (key, p1) =>
    let fieldNo := (key >>> 3).toNat
    let wire := (key &&& 7).toNat
    if fieldNo == 0 || fieldNo > 0x1fffffff then none
    else if wire == 0 then
      match pbReadVarint b p1 stop with
      | none => none
      | some (v, p2) => some (fieldNo, 0, v, p1, p2 - p1, p2)
    else if wire == 1 then
      if p1 + 8 > stop then none else some (fieldNo, 1, 0, p1, 8, p1 + 8)
    else if wire == 2 then
      match pbReadVarint b p1 stop with
      | none => none
      | some (l, p2) =>
        let ln := l.toNat
        if p2 + ln > stop then none else some (fieldNo, 2, 0, p2, ln, p2 + ln)
    else if wire == 5 then
      if p1 + 4 > stop then none else some (fieldNo, 5, 0, p1, 4, p1 + 4)
    else none

/-- Decodes a `ServerReflectionRequest` from raw protobuf bytes. Returns `none` if malformed. -/
def decodeReflectionRequest (body : ByteArray) : Option ReflectionRequest := Id.run do
  let mut pos := 0
  let mut host := ""
  let mut kind : ReflectionReqKind := .none
  for _ in [0:body.size + 1] do
    if pos >= body.size then
      break
    match pbReadField body pos body.size with
    | none => return none
    | some (fnum, fwire, _, foff, flen, pNext) =>
      pos := pNext
      if fnum == 1 then
        if fwire != 2 then return none
        host := String.fromUTF8! (body.extract foff (foff + flen))
      else if fnum == 3 then
        if fwire != 2 then return none
        kind := .fileByFilename (String.fromUTF8! (body.extract foff (foff + flen)))
      else if fnum == 4 then
        if fwire != 2 then return none
        kind := .fileContainingSymbol (String.fromUTF8! (body.extract foff (foff + flen)))
      else if fnum == 5 then
        if fwire != 2 then return none
        kind := .fileContainingExtension (body.extract foff (foff + flen))
      else if fnum == 6 then
        if fwire != 2 then return none
        kind := .allExtensionNumbersOfType (String.fromUTF8! (body.extract foff (foff + flen)))
      else if fnum == 7 then
        if fwire != 2 then return none
        kind := .listServices (String.fromUTF8! (body.extract foff (foff + flen)))
  return some ⟨host, kind⟩

inductive ReflectionRespKind where
  | empty
  | fileDescriptorResponse (descriptors : Array ByteArray)
  | allExtensionNumbersResponse (baseType : String) (extNumbers : Array UInt64)
  | listServicesResponse (services : Array String)
  | errorResponse (code : Nat) (message : String)
  deriving Inhabited

structure ReflectionResponse where
  validHost : String
  originalRequest : ByteArray
  kind : ReflectionRespKind
  grpcStatus : Nat
  grpcMessage : String
  deriving Inhabited

/-- Encodes a `ServerReflectionResponse` message (wire-compatible with `grpc.reflection.v1` and `v1alpha`). -/
def encodeReflectionResponse (resp : ReflectionResponse) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 256
  if resp.validHost != "" then
    out := out ++ pbString 1 resp.validHost
  if resp.originalRequest.size > 0 then
    out := out ++ pbBytes 2 resp.originalRequest
  match resp.kind with
  | .empty => pure ()
  | .fileDescriptorResponse descs =>
    let mut inner := ByteArray.emptyWithCapacity 256
    for d in descs do
      inner := inner ++ pbBytes 1 d
    out := out ++ pbMsg 4 inner
  | .allExtensionNumbersResponse baseType nums =>
    let mut inner := if baseType != "" then pbString 1 baseType else ByteArray.empty
    for n in nums do
      inner := inner ++ pbVarint 2 n
    out := out ++ pbMsg 5 inner
  | .listServicesResponse svcs =>
    let mut inner := ByteArray.emptyWithCapacity 256
    for s in svcs do
      inner := inner ++ pbMsg 1 (pbString 1 s)
    out := out ++ pbMsg 6 inner
  | .errorResponse code msg =>
    let inner := pbVarint 1 code.toUInt64 ++ pbString 2 msg
    out := out ++ pbMsg 7 inner
  return out

/-- Decodes a `ServerReflectionResponse` protobuf message. -/
def decodeReflectionResponse (body : ByteArray) : Option ReflectionResponse := Id.run do
  let mut r := Protobuf.Reader.over body 0 body.size
  let mut validHost := ""
  let mut origReq := ByteArray.empty
  let mut kind : ReflectionRespKind := .empty
  for _ in [0:body.size + 1] do
    let (r2, fld) := Protobuf.next body r
    r := r2
    match fld with
    | none => break
    | some f =>
      if f.number == 1 && f.wire == 2 then
        validHost := String.fromUTF8! (body.extract f.off (f.off + f.len))
      else if f.number == 2 && f.wire == 2 then
        origReq := body.extract f.off (f.off + f.len)
      else if f.number == 4 && f.wire == 2 then
        let mut ir := Protobuf.Reader.over body f.off f.len
        let mut descs : Array ByteArray := #[]
        for _ in [0:f.len + 1] do
          let (ir2, ifld) := Protobuf.next body ir
          ir := ir2
          match ifld with
          | none => break
          | some x =>
            if x.number == 1 && x.wire == 2 then
              descs := descs.push (body.extract x.off (x.off + x.len))
        if ir.bad then return none
        kind := .fileDescriptorResponse descs
      else if f.number == 5 && f.wire == 2 then
        let mut ir := Protobuf.Reader.over body f.off f.len
        let mut baseType := ""
        let mut nums : Array UInt64 := #[]
        for _ in [0:f.len + 1] do
          let (ir2, ifld) := Protobuf.next body ir
          ir := ir2
          match ifld with
          | none => break
          | some x =>
            if x.number == 1 && x.wire == 2 then
              baseType := String.fromUTF8! (body.extract x.off (x.off + x.len))
            else if x.number == 2 && x.wire == 0 then
              nums := nums.push x.varint
        if ir.bad then return none
        kind := .allExtensionNumbersResponse baseType nums
      else if f.number == 6 && f.wire == 2 then
        let mut ir := Protobuf.Reader.over body f.off f.len
        let mut svcs : Array String := #[]
        for _ in [0:f.len + 1] do
          let (ir2, ifld) := Protobuf.next body ir
          ir := ir2
          match ifld with
          | none => break
          | some x =>
            if x.number == 1 && x.wire == 2 then
              let mut sr := Protobuf.Reader.over body x.off x.len
              for _ in [0:x.len + 1] do
                let (sr2, sfld) := Protobuf.next body sr
                sr := sr2
                match sfld with
                | none => break
                | some sf =>
                  if sf.number == 1 && sf.wire == 2 then
                    svcs := svcs.push (String.fromUTF8! (body.extract sf.off (sf.off + sf.len)))
              if sr.bad then return none
        if ir.bad then return none
        kind := .listServicesResponse svcs
      else if f.number == 7 && f.wire == 2 then
        let mut ir := Protobuf.Reader.over body f.off f.len
        let mut code : Nat := 0
        let mut msg := ""
        for _ in [0:f.len + 1] do
          let (ir2, ifld) := Protobuf.next body ir
          ir := ir2
          match ifld with
          | none => break
          | some x =>
            if x.number == 1 && x.wire == 0 then
              code := x.varint.toNat
            else if x.number == 2 && x.wire == 2 then
              msg := String.fromUTF8! (body.extract x.off (x.off + x.len))
        if ir.bad then return none
        kind := .errorResponse code msg
  if r.bad then
    return none
  return some ⟨validHost, origReq, kind, grpcOk, ""⟩

/-- Handles one `ServerReflectionRequest` against `reg` (matching `zui/src/serve/reflection.zig`). -/
def handleReflectionRequest (reg : ReflectionRegistry) (reqBody : ByteArray) : ReflectionResponse :=
  match decodeReflectionRequest reqBody with
  | none =>
    ⟨"", ByteArray.empty, .empty, grpcOk, ""⟩
  | some req =>
    let orig := encodeReflectionRequest req
    match req.kind with
    | .none =>
      ⟨req.host, orig, .errorResponse grpcInvalidArgument "invalid MessageRequest", grpcInvalidArgument, "invalid MessageRequest"⟩
    | .fileContainingExtension _ =>
      ⟨req.host, orig, .errorResponse grpcNotFound "extensions are not supported", grpcNotFound, "extensions are not supported"⟩
    | .fileByFilename name =>
      match reg.findFileByName name with
      | none =>
        let msg := s!"file '{name}' not found"
        ⟨req.host, orig, .errorResponse grpcNotFound msg, grpcNotFound, msg⟩
      | some fd =>
        ⟨req.host, orig, .fileDescriptorResponse #[fd], grpcOk, ""⟩
    | .fileContainingSymbol sym =>
      match reg.findFileContainingSymbol sym with
      | none =>
        let msg := s!"symbol '{sym}' not found"
        ⟨req.host, orig, .errorResponse grpcNotFound msg, grpcNotFound, msg⟩
      | some fd =>
        ⟨req.host, orig, .fileDescriptorResponse #[fd], grpcOk, ""⟩
    | .allExtensionNumbersOfType typ =>
      ⟨req.host, orig, .allExtensionNumbersResponse typ #[], grpcOk, ""⟩
    | .listServices _ =>
      ⟨req.host, orig, .listServicesResponse reg.services, grpcOk, ""⟩

-- ============================================================================
-- MovePackageService Introspection & Protobuf Response Builders
-- ============================================================================

structure MoveDatatypeInfo where
  packageId : String
  moduleName : String
  name : String
  /-- `1` = STRUCT, `2` = ENUM (matching `sui.rpc.v2.DatatypeDescriptor.DatatypeKind`). -/
  kind : Nat
  abilities : Array Nat
  typeParamCount : Nat
  fieldNames : Array String
  variantNames : Array String
  deriving Inhabited

structure MoveFunctionInfo where
  packageId : String
  moduleName : String
  name : String
  visibility : Nat
  isEntry : Bool
  typeParamCount : Nat
  paramCount : Nat
  returnCount : Nat
  deriving Inhabited

structure MoveModuleInfo where
  name : String
  datatypes : Array MoveDatatypeInfo
  functions : Array MoveFunctionInfo
  deriving Inhabited

structure MovePackageInfo where
  storageId : String
  originalId : String
  version : UInt64
  modules : Array MoveModuleInfo
  deriving Inhabited

private def decodeAbilityBits (bits : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  if (bits &&& 0x1) != 0 then out := out.push 1 -- COPY
  if (bits &&& 0x2) != 0 then out := out.push 2 -- DROP
  if (bits &&& 0x4) != 0 then out := out.push 3 -- STORE
  if (bits &&& 0x8) != 0 then out := out.push 4 -- KEY
  return out

private def safeIdent (cm : Move.Format.CompiledModule) (idx : Nat) : String :=
  if idx < cm.identifiers.size then String.fromUTF8! cm.identifiers[idx]! else ""

/-- Introspects a `Move.Format.CompiledModule` into `MoveModuleInfo` for `MovePackageService`. -/
def introspectCompiledModule (pkgId : String) (cm : Move.Format.CompiledModule) : MoveModuleInfo := Id.run do
  let modName :=
    if cm.selfModuleHandleIdx < cm.moduleHandles.size then
      safeIdent cm cm.moduleHandles[cm.selfModuleHandleIdx]!.name
    else ""
  let mut dts : Array MoveDatatypeInfo := #[]
  for sd in cm.structDefs do
    if sd.structHandle < cm.datatypeHandles.size then
      let dh := cm.datatypeHandles[sd.structHandle]!
      let mut fNames : Array String := Array.emptyWithCapacity sd.fields.size
      for fd in sd.fields do
        fNames := fNames.push (safeIdent cm fd.name)
      dts := dts.push {
        packageId := pkgId,
        moduleName := modName,
        name := safeIdent cm dh.name,
        kind := 1,
        abilities := decodeAbilityBits dh.abilities,
        typeParamCount := dh.typeParameters.size,
        fieldNames := fNames,
        variantNames := #[]
      }
  for ed in cm.enumDefs do
    if ed.enumHandle < cm.datatypeHandles.size then
      let dh := cm.datatypeHandles[ed.enumHandle]!
      let mut vNames : Array String := Array.emptyWithCapacity ed.variants.size
      for vd in ed.variants do
        vNames := vNames.push (safeIdent cm vd.variantName)
      dts := dts.push {
        packageId := pkgId,
        moduleName := modName,
        name := safeIdent cm dh.name,
        kind := 2,
        abilities := decodeAbilityBits dh.abilities,
        typeParamCount := dh.typeParameters.size,
        fieldNames := #[],
        variantNames := vNames
      }
  let mut fns : Array MoveFunctionInfo := #[]
  for fd in cm.functionDefs do
    if fd.function < cm.functionHandles.size then
      let fh := cm.functionHandles[fd.function]!
      let pCount := if fh.parameters < cm.signatures.size then cm.signatures[fh.parameters]!.size else 0
      let rCount := if fh.return_ < cm.signatures.size then cm.signatures[fh.return_]!.size else 0
      fns := fns.push {
        packageId := pkgId,
        moduleName := modName,
        name := safeIdent cm fh.name,
        visibility := fd.visibility,
        isEntry := fd.isEntry,
        typeParamCount := fh.typeParameters.size,
        paramCount := pCount,
        returnCount := rCount
      }
  return ⟨modName, dts, fns⟩

def introspectPackageModules (storageId originalId : String) (version : UInt64)
    (modules : Array Move.Format.CompiledModule) : MovePackageInfo := Id.run do
  let mut out : Array MoveModuleInfo := Array.emptyWithCapacity modules.size
  for cm in modules do
    out := out.push (introspectCompiledModule storageId cm)
  return ⟨storageId, originalId, version, out⟩

def findDatatype (pkg : MovePackageInfo) (moduleName datatypeName : String) : Option MoveDatatypeInfo := Id.run do
  for m in pkg.modules do
    if m.name == moduleName then
      for d in m.datatypes do
        if d.name == datatypeName then
          return some d
  return none

def findFunction (pkg : MovePackageInfo) (moduleName funcName : String) : Option MoveFunctionInfo := Id.run do
  for m in pkg.modules do
    if m.name == moduleName then
      for f in m.functions do
        if f.name == funcName then
          return some f
  return none

/-- Encodes a `sui.rpc.v2.DatatypeDescriptor` message body. -/
def encodeDatatypeDescriptor (dt : MoveDatatypeInfo) : ByteArray := Id.run do
  let typeName := dt.packageId ++ "::" ++ dt.moduleName ++ "::" ++ dt.name
  let mut out :=
    pbString 1 typeName ++
    pbString 2 dt.packageId ++
    pbString 3 dt.moduleName ++
    pbString 4 dt.name ++
    pbVarint 5 dt.kind.toUInt64
  for ab in dt.abilities do
    out := out ++ pbVarint 6 ab.toUInt64
  for _ in [0:dt.typeParamCount] do
    out := out ++ pbMsg 7 ByteArray.empty
  for fn in dt.fieldNames do
    out := out ++ pbMsg 8 (pbString 1 fn)
  for vn in dt.variantNames do
    out := out ++ pbMsg 9 (pbString 1 vn)
  return out

/-- Encodes a `sui.rpc.v2.FunctionDescriptor` message body. -/
def encodeFunctionDescriptor (fn : MoveFunctionInfo) : ByteArray := Id.run do
  let mut out :=
    pbString 1 fn.name ++
    pbVarint 2 fn.visibility.toUInt64 ++
    pbBool 3 fn.isEntry
  for _ in [0:fn.typeParamCount] do
    out := out ++ pbMsg 4 ByteArray.empty
  for i in [0:fn.paramCount] do
    out := out ++ pbMsg 5 (pbVarint 1 i.toUInt64)
  for i in [0:fn.returnCount] do
    out := out ++ pbMsg 6 (pbVarint 1 i.toUInt64)
  return out

/-- Encodes a `sui.rpc.v2.Module` message body. -/
def encodeModuleDescriptor (m : MoveModuleInfo) : ByteArray := Id.run do
  let mut out := pbString 1 m.name
  for dt in m.datatypes do
    out := out ++ pbMsg 3 (encodeDatatypeDescriptor dt)
  for fn in m.functions do
    out := out ++ pbMsg 4 (encodeFunctionDescriptor fn)
  return out

/-- Encodes `sui.rpc.v2.GetPackageResponse { Package package = 1; }`. -/
def encodeGetPackageResponse (pkg : MovePackageInfo) : ByteArray := Id.run do
  let mut body :=
    pbString 1 pkg.storageId ++
    pbString 2 pkg.originalId ++
    pbVarint 3 pkg.version
  for m in pkg.modules do
    body := body ++ pbMsg 4 (encodeModuleDescriptor m)
  return pbMsg 1 body

/-- Encodes `sui.rpc.v2.GetDatatypeResponse { DatatypeDescriptor datatype = 1; }`. -/
def encodeGetDatatypeResponse (dt : MoveDatatypeInfo) : ByteArray :=
  pbMsg 1 (encodeDatatypeDescriptor dt)

/-- Encodes `sui.rpc.v2.GetFunctionResponse { FunctionDescriptor function = 1; }`. -/
def encodeGetFunctionResponse (fn : MoveFunctionInfo) : ByteArray :=
  pbMsg 1 (encodeFunctionDescriptor fn)

/-- Encodes `sui.rpc.v2.ListPackageVersionsResponse { repeated PackageVersion versions = 1; }`. -/
def encodeListPackageVersionsResponse (originalId : String) (versions : Array (String × UInt64)) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 128
  for v in versions do
    let pv := pbString 1 v.1 ++ pbVarint 2 v.2 ++ pbString 3 originalId
    out := out ++ pbMsg 1 pv
  return out

end RpcReflection
end Sui
