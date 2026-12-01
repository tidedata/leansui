import Fast
import Crypto.Blake2b
import Encoding.Bcs
import Encoding.Hex
import Encoding.Base64
import Sui.UserSig
import Sui.RpcProto

/-!
# Move Object Display v1/v2, SuiNS Domain Resolver & SignatureVerificationService (`Sui.RpcDisplay`)

Pure-Lean 4 implementations matching `zui/src/serve/objdisplay.zig`, `zui/src/serve/display/`,
`zui/src/serve/names.zig`, and `zui/src/serve/verifysig.zig`:

1. **Move Object Display v1/v2 Template Engine**:
   - Parses `{path.subpath}` placeholders, escaped `{{`/`}}`, Display v2 fallback alternates
     `{missing | fallback}`, and transforms (`:str`, `:hex`, `:upper`, `:lower`, `:url`, `:b64`, `:json`).
   - Enforces strict depth, path-segment, placeholder-count, and output-byte-size caps
     preventing template-expansion bombs.
   - Derives deterministic Sui `dynamicFieldId` and Display v2 `displayObjectId` via BLAKE2b-256.
2. **SuiNS Domain Resolver (`NameService`)**:
   - Normalizes `@alice`, `sub@alice`, `alice.sui`, `sub.alice.sui`, `a*b*sui` to canonical lowercase
     dot-separated domains (label length `1..63`, charset `[a-z0-9-]`, no leading/trailing hyphens,
     max length `200`, at least 2 labels).
   - Derives deterministic SuiNS `Domain` forward and reverse dynamic-field IDs (`BLAKE2b-256`)
     matching mainnet/testnet SuiNS registry addresses.
   - Enforces expiration timestamp checks (`expirationMs > nowMs`; `expirationMs ≤ nowMs → expired`),
     parent NFT binding for leaf records, and forward-verified `reverseLookupName`.
3. **`SignatureVerificationService` (`verifySignatureRpc`)**:
   - Intent-scoped BLAKE2b-256 signing digest binding for `TransactionData` (`00 00 00`) and
     `PersonalMessage` (`03 00 00`), rejecting invalid intents and unsupported scheme flags.
   - Verifies Ed25519, Secp256k1, Secp256r1, MultiSig, Passkey, and zkLogin signatures via
     `Sui.UserSig` with address matching and optional `AddressAliases` authorization.
-/

namespace Sui
namespace RpcDisplay

-- ============================================================================
-- Shared Helpers: ULEB128 & Dynamic Field ID Derivation
-- ============================================================================

/-- Encodes `n` as unsigned LEB128 (BCS length prefix). -/
def pushUleb128 (b : ByteArray) (n0 : Nat) : ByteArray := Id.run do
  let mut out := b
  let mut x := n0
  for _ in [0:10] do
    let lo := (x % 128).toUInt8
    x := x / 128
    if x == 0 then
      out := out.push lo
      break
    else
      out := out.push (lo ||| 0x80)
  return out

/-- Derives a Sui dynamic field ObjectID:
`BLAKE2b-256(0xf0 || parent (32B) || u64le(keyBytes.size) || keyBytes || keyTypeTagBcs)`. -/
def deriveDynamicFieldId (parent keyTypeTagBcs keyBytes : ByteArray) : ByteArray :=
  let pre :=
    (ByteArray.emptyWithCapacity (1 + parent.size + 8 + keyBytes.size + keyTypeTagBcs.size)).push 0xf0
  let pre := pre ++ parent
  let pre := Fast.push64 pre keyBytes.size.toUInt64
  let pre := pre ++ keyBytes ++ keyTypeTagBcs
  Blake2b.hash256 pre

private def systemObjId (lastByte : UInt8) : ByteArray :=
  let b := Fast.zeroed 31 32
  b.push lastByte

/-- Display v2 registry object `0xd` and framework package `0x2`. -/
def displayRegistryId : ByteArray := systemObjId 0x0d
def suiFrameworkId : ByteArray := systemObjId 0x02

/-- Derives the Display v2 object ID for a Move struct (`structTagBcs` without leading tag byte 7),
matching `zui/src/serve/objdisplay.zig`: `0x2::derived_object::DerivedObjectKey<0x2::display_registry::DisplayKey<T>>`
under `0xd` with key bytes `[0]`. -/
def displayObjectId (structTagBcs : ByteArray) : ByteArray := Id.run do
  let mut tag := ByteArray.emptyWithCapacity (96 + structTagBcs.size)
  tag := tag.push 7 ++ suiFrameworkId
  tag := pushUleb128 tag 14 ++ "derived_object".toUTF8
  tag := pushUleb128 tag 16 ++ "DerivedObjectKey".toUTF8
  tag := pushUleb128 tag 1
  tag := tag.push 7 ++ suiFrameworkId
  tag := pushUleb128 tag 16 ++ "display_registry".toUTF8
  tag := pushUleb128 tag 10 ++ "DisplayKey".toUTF8
  tag := pushUleb128 tag 1
  tag := tag.push 7 ++ structTagBcs
  return deriveDynamicFieldId displayRegistryId tag ((ByteArray.emptyWithCapacity 1).push 0)

-- ============================================================================
-- Part 1: Move Object Display v1 / v2 Template Engine
-- ============================================================================

structure DisplayLimits where
  maxDepth : Nat
  maxOutputSize : Nat
  maxPlaceholders : Nat
  maxPathSegments : Nat
  deriving Inhabited

def DisplayLimits.default : DisplayLimits :=
  { maxDepth := 32,
    maxOutputSize := 1024 * 1024,
    maxPlaceholders := 256,
    maxPathSegments := 16 }

inductive TemplatePart where
  | literal (text : String)
  | placeholder (path : Array String) (fallback : Option (Array String)) (transform : String)
  deriving Inhabited

def TemplatePart.isPlaceholder (p : TemplatePart) : Bool :=
  match p with
  | .literal _ => false
  | .placeholder _ _ _ => true

def TemplatePart.maxSegments (p : TemplatePart) : Nat :=
  match p with
  | .literal _ => 0
  | .placeholder path fb _ =>
    match fb with
    | none => path.size
    | some fbPath => if path.size >= fbPath.size then path.size else fbPath.size

structure ParseTemplateResult where
  ok : Bool
  parts : Array TemplatePart
  placeholderCount : Nat
  error : String
  deriving Inhabited

def trimAsciiBytes (b : ByteArray) : ByteArray := Id.run do
  let mut a := 0
  for _ in [0:b.size] do
    if a < b.size && (b[a]! == 32 || b[a]! == 9) then a := a + 1 else break
  let mut e := b.size
  for _ in [0:b.size] do
    if e > a && (b[e - 1]! == 32 || b[e - 1]! == 9) then e := e - 1 else break
  return b.extract a e

def isIdentChar (c : UInt8) : Bool :=
  (c >= 97 && c <= 122) || (c >= 65 && c <= 90) || (c >= 48 && c <= 57) || c == 95 || c == 45

/-- Parses a dotted field path like `meta.author.name` enforcing segment count `1..maxSegs`. -/
def parseFieldPath (raw : ByteArray) (maxSegs : Nat) : Option (Array String) := Id.run do
  let trimmed := trimAsciiBytes raw
  if trimmed.size == 0 || maxSegs == 0 then
    return none
  let mut segs : Array String := #[]
  let mut start := 0
  for i in [0:trimmed.size] do
    if trimmed[i]! == 46 then
      let seg := trimmed.extract start i
      if seg.size == 0 then
        return none
      for j in [0:seg.size] do
        if !isIdentChar seg[j]! then
          return none
      segs := segs.push (String.fromUTF8! seg)
      if segs.size > maxSegs then
        return none
      start := i + 1
  let last := trimmed.extract start trimmed.size
  if last.size == 0 then
    return none
  for j in [0:last.size] do
    if !isIdentChar last[j]! then
      return none
  segs := segs.push (String.fromUTF8! last)
  if segs.size == 0 || segs.size > maxSegs then
    return none
  return some segs

/-- Parses the inside of `{...}`: supports `{a.b}`, `{a.b:hex}`, `{missing | fallback}`,
and `{missing | fallback:upper}`. -/
def parsePlaceholderExpr (raw : ByteArray) (limits : DisplayLimits) : Option TemplatePart := Id.run do
  let maxSegs := if limits.maxDepth < limits.maxPathSegments then limits.maxDepth else limits.maxPathSegments
  let b := trimAsciiBytes raw
  if b.size == 0 || maxSegs == 0 then
    return none
  -- Split optional `:transform` from right (only if not inside `::`)
  let mut colonPos : Option Nat := none
  for i in [0:b.size] do
    if b[i]! == 58 then
      colonPos := some i
  let (exprPart, transform) :=
    match colonPos with
    | none => (b, "")
    | some ci =>
      let tf := trimAsciiBytes (b.extract (ci + 1) b.size)
      (trimAsciiBytes (b.extract 0 ci), String.fromUTF8! tf)
  -- Split optional Display v2 alternate `primary | fallback`
  let mut pipePos : Option Nat := none
  for i in [0:exprPart.size] do
    if exprPart[i]! == 124 then
      pipePos := some i
      break
  match pipePos with
  | none =>
    match parseFieldPath exprPart maxSegs with
    | none => return none
    | some path => return some (.placeholder path none transform)
  | some pi =>
    let lhs := exprPart.extract 0 pi
    let rhs := exprPart.extract (pi + 1) exprPart.size
    match parseFieldPath lhs maxSegs, parseFieldPath rhs maxSegs with
    | some p1, some p2 => return some (.placeholder p1 (some p2) transform)
    | _, _ => return none

/-- Parses a Display v1/v2 template string with `{path.subpath}`, escaped `{{`/`}}`,
and strict bounds on placeholder count (`≤ limits.maxPlaceholders`) and path depth
(`≤ min limits.maxDepth limits.maxPathSegments`). Total (no `partial`). -/
def parseTemplate (src : String) (limits : DisplayLimits) : ParseTemplateResult := Id.run do
  let raw := src.toUTF8
  let mut parts : Array TemplatePart := #[]
  let mut litBuf := ByteArray.emptyWithCapacity 64
  let mut placeholders : Nat := 0
  let mut i : Nat := 0
  for _ in [0:raw.size + 1] do
    if i >= raw.size then
      break
    let c := raw[i]!
    if c == 123 then -- '{'
      if i + 1 < raw.size && raw[i + 1]! == 123 then
        litBuf := litBuf.push 123
        i := i + 2
      else
        if litBuf.size > 0 then
          parts := parts.push (.literal (String.fromUTF8! litBuf))
          litBuf := ByteArray.empty
        let mut j := i + 1
        let mut foundClose := false
        for _ in [0:raw.size] do
          if j >= raw.size then
            break
          if raw[j]! == 123 then
            return ⟨false, #[], 0, "nested '{' in display template"⟩
          if raw[j]! == 125 then
            foundClose := true
            break
          j := j + 1
        if !foundClose then
          return ⟨false, #[], 0, "unclosed '{' in display template"⟩
        if placeholders >= limits.maxPlaceholders then
          return ⟨false, #[], 0, "display template exceeds max placeholders"⟩
        let inner := raw.extract (i + 1) j
        match parsePlaceholderExpr inner limits with
        | none => return ⟨false, #[], 0, "invalid display placeholder expression"⟩
        | some part =>
          parts := parts.push part
          placeholders := placeholders + 1
          i := j + 1
    else if c == 125 then -- '}'
      if i + 1 < raw.size && raw[i + 1]! == 125 then
        litBuf := litBuf.push 125
        i := i + 2
      else
        return ⟨false, #[], 0, "unmatched '}' in display template"⟩
    else
      litBuf := litBuf.push c
      i := i + 1
  if litBuf.size > 0 then
    parts := parts.push (.literal (String.fromUTF8! litBuf))
  return ⟨true, parts, placeholders, ""⟩

/-- Joins path segments with `.` (`#["meta", "url"]` -> `"meta.url"`). -/
def joinPathDot (path : Array String) : String := Id.run do
  let mut out := ""
  for i in [0:path.size] do
    if i > 0 then
      out := out ++ "."
    out := out ++ path[i]!
  return out

/-- Resolves a dotted field path against a key-value Move struct field map. -/
def resolveFieldPath (fields : Array (String × String)) (path : Array String) : Option String := Id.run do
  let key := joinPathDot path
  for entry in fields do
    if entry.1 == key then
      return some entry.2
  return none

private def asciiUpperString (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    let c := b[i]!
    out := out.push (if c >= 97 && c <= 122 then c - 32 else c)
  return String.fromUTF8! out

private def asciiLowerString (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    let c := b[i]!
    out := out.push (if c >= 65 && c <= 90 then c + 32 else c)
  return String.fromUTF8! out

private def isUnreservedUrlByte (c : UInt8) : Bool :=
  (c >= 97 && c <= 122) || (c >= 65 && c <= 90) || (c >= 48 && c <= 57) ||
  c == 45 || c == 46 || c == 95 || c == 126

private def hexUpperNibble (n : Nat) : UInt8 :=
  if n < 10 then (48 + n).toUInt8 else (55 + n).toUInt8

private def urlEncodeString (s : String) : String := Id.run do
  let b := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity (b.size * 3)
  for i in [0:b.size] do
    let c := b[i]!
    if isUnreservedUrlByte c then
      out := out.push c
    else
      out := out.push 37
      out := out.push (hexUpperNibble (c.toNat / 16))
      out := out.push (hexUpperNibble (c.toNat % 16))
  return String.fromUTF8! out

/-- Applies a Display v2 transform (`""`/`str`, `hex`, `upper`, `lower`, `url`, `b64`, `json`). -/
def applyTransform (val transform : String) : Option String :=
  if transform == "" || transform == "str" then some val
  else if transform == "hex" then some (Hex.encode val.toUTF8)
  else if transform == "upper" then some (asciiUpperString val)
  else if transform == "lower" then some (asciiLowerString val)
  else if transform == "url" then some (urlEncodeString val)
  else if transform == "b64" then some (Base64.encode val.toUTF8)
  else if transform == "json" then some ("\"" ++ val ++ "\"")
  else none

structure RenderOneResult where
  ok : Bool
  value : String
  error : String
  deriving Inhabited

/-- Renders a single Display template against `fields`, strictly bounding the rendered output to
at most `maxBytes` UTF-8 bytes at every concatenation step (anti-expansion-bomb guard). -/
def renderTemplateBounded (src : String) (fields : Array (String × String))
    (limits : DisplayLimits) (maxBytes : Nat) : RenderOneResult := Id.run do
  let parsed := parseTemplate src limits
  if !parsed.ok then
    return ⟨false, "", parsed.error⟩
  let mut out := ""
  for part in parsed.parts do
    let mut piece := ""
    match part with
    | .literal txt => piece := txt
    | .placeholder path fb transform =>
      let resolved :=
        match resolveFieldPath fields path with
        | some v => some v
        | none =>
          match fb with
          | some fbPath => resolveFieldPath fields fbPath
          | none => none
      match resolved with
      | none => return ⟨false, "", s!"missing display field '{joinPathDot path}'"⟩
      | some rawVal =>
        match applyTransform rawVal transform with
        | none => return ⟨false, "", s!"unknown display transform '{transform}'"⟩
        | some tv => piece := tv
    if out.utf8ByteSize + piece.utf8ByteSize > maxBytes then
      return ⟨false, "", "Display produces too much output"⟩
    out := out ++ piece
  return ⟨true, out, ""⟩

/-- Renders a single Display template against `fields` with cap `limits.maxOutputSize`. -/
def renderTemplate (src : String) (fields : Array (String × String)) (limits : DisplayLimits) : RenderOneResult :=
  renderTemplateBounded src fields limits limits.maxOutputSize

structure DisplayResult where
  rendered : Array (String × String)
  errors : Array (String × String)
  wholeError : Option String
  deriving Inhabited

def hasNameIn (arr : Array String) (name : String) : Bool := Id.run do
  for x in arr do
    if x == name then
      return true
  return false

/-- Renders a full Display v1/v2 field map (`templates : Array (name × template)`) against
object `fields`, enforcing duplicate-name rejection and a shared total output budget
`≤ limits.maxOutputSize` across all rendered fields. -/
def renderDisplay (templates : Array (String × String)) (fields : Array (String × String))
    (limits : DisplayLimits) : DisplayResult := Id.run do
  let mut seenNames : Array String := #[]
  let mut rendered : Array (String × String) := #[]
  let mut errors : Array (String × String) := #[]
  let mut usedBytes : Nat := 0
  for entry in templates do
    let name := entry.1
    let tmpl := entry.2
    if name == "" then
      return ⟨#[], #[], some "Display name pattern produced no output"⟩
    if hasNameIn seenNames name then
      return ⟨#[], #[], some s!"Duplicate name \"{name}\""⟩
    seenNames := seenNames.push name
    let remaining := limits.maxOutputSize - usedBytes
    let res := renderTemplateBounded tmpl fields limits remaining
    if res.ok then
      if usedBytes + res.value.utf8ByteSize > limits.maxOutputSize then
        return ⟨#[], #[], some "Display produces too much output"⟩
      usedBytes := usedBytes + res.value.utf8ByteSize
      rendered := rendered.push (name, res.value)
    else if res.error == "Display produces too much output" then
      return ⟨#[], #[], some "Display produces too much output"⟩
    else
      errors := errors.push (name, res.error)
  return ⟨rendered, errors, none⟩

-- ============================================================================
-- Part 2: SuiNS Domain Resolver (`NameService`)
-- ============================================================================

def maxDomainLength : Nat := 200
def minLabelLength : Nat := 1
def maxLabelLength : Nat := 63

@[inline] def asciiLowerByte (c : UInt8) : UInt8 :=
  if c >= 65 && c <= 90 then c + 32 else c

@[inline] def isValidLabelByte (c : UInt8) : Bool :=
  (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c == 45

/-- Lowercases all ASCII `A..Z` bytes in `b`. -/
def lowercaseBytes (b : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [0:b.size] do
    out := out.push (asciiLowerByte b[i]!)
  return out

/-- True iff `target` appears in `b`. -/
def containsByte (b : ByteArray) (target : UInt8) : Bool := Id.run do
  for i in [0:b.size] do
    if b[i]! == target then
      return true
  return false

/-- First index of `target` in `b`, or `none`. -/
def findByte (b : ByteArray) (target : UInt8) : Option Nat := Id.run do
  for i in [0:b.size] do
    if b[i]! == target then
      return some i
  return none

/-- Splits `b` on every occurrence of separator byte `sep`. -/
def splitByte (b : ByteArray) (sep : UInt8) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut cur := ByteArray.empty
  for i in [0:b.size] do
    let c := b[i]!
    if c == sep then
      out := out.push cur
      cur := ByteArray.empty
    else
      cur := cur.push c
  out := out.push cur
  return out

/-- Joins non-empty label byte arrays with `.` (`0x2e`). -/
def joinDotBytes (labels : Array ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 64
  for i in [0:labels.size] do
    if i > 0 then
      out := out.push 46
    out := out ++ labels[i]!
  return out

/-- Validates a single lowercase SuiNS domain label:
length `1..63`, every byte in `[a-z0-9-]`, no leading or trailing `-`. -/
def isValidLabelBytes (label : ByteArray) : Bool := Id.run do
  if label.size < minLabelLength || label.size > maxLabelLength then
    return false
  if label[0]! == 45 || label[label.size - 1]! == 45 then
    return false
  for i in [0:label.size] do
    if !isValidLabelByte label[i]! then
      return false
  return true

/-- Parses and normalizes a SuiNS domain byte array into canonical lowercase dot-order labels
(leaf first, TLD last), supporting `@alice`, `sub@alice`, `alice.sui`, `sub.alice.sui`,
and `*` separator. Returns `none` on any invalid domain. -/
def parseDomainLabelsBytes (raw : ByteArray) : Option (Array ByteArray) := Id.run do
  if raw.size == 0 || raw.size > maxDomainLength then
    return none
  let lower := lowercaseBytes raw
  let hasDot := containsByte lower 46
  let hasStar := containsByte lower 42
  if hasDot && hasStar then
    return none
  let sep : UInt8 := if hasStar then 42 else 46
  let formatted :=
    match findByte lower 64 with
    | none => lower
    | some atPos =>
      let before := lower.extract 0 atPos
      let after := lower.extract (atPos + 1) lower.size
      if after.size == 0 || containsByte after 64 || containsByte after sep then
        ByteArray.empty
      else
        let pfx := if before.size > 0 then before.push sep else ByteArray.empty
        ((pfx ++ after).push sep) ++ "sui".toUTF8
  if formatted.size == 0 then
    return none
  let labels := splitByte formatted sep
  if labels.size < 2 then
    return none
  for l in labels do
    if !isValidLabelBytes l then
      return none
  let joined := joinDotBytes labels
  if joined.size > maxDomainLength then
    return none
  return some labels

/-- Normalizes raw SuiNS domain bytes into canonical lowercase dot-separated bytes. -/
def normalizeNameBytes (raw : ByteArray) : Option ByteArray :=
  match parseDomainLabelsBytes raw with
  | none => none
  | some labels => some (joinDotBytes labels)

/-- Normalizes a SuiNS domain name (`@alice`, `sub@alice`, `ALICE.SUI`, `sub.alice.sui`, `a*b*sui`)
into canonical lowercase dot format (e.g. `"alice.sui"`, `"sub.alice.sui"`), or `none` if invalid. -/
def normalizeName (raw : String) : Option String :=
  match normalizeNameBytes raw.toUTF8 with
  | none => none
  | some b => some (String.fromUTF8! b)

/-- Reverses dot-order labels (leaf-first) into SuiNS on-chain storage order (TLD-first). -/
def toStorageLabels (dotLabels : Array ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity dotLabels.size
  for i in [0:dotLabels.size] do
    out := out.push dotLabels[dotLabels.size - 1 - i]!
  return out

structure SuinsConfig where
  packageId : ByteArray
  registryId : ByteArray
  reverseRegistryId : ByteArray
  deriving Inhabited

def SuinsConfig.mainnet : SuinsConfig :=
  { packageId := Hex.decode "d22b24490e0bae52676651b4f56660a5ff8022a2576e0089f79b3c88d44e08f0",
    registryId := Hex.decode "e64cd9db9f829c6cc405d9790bd71567ae07259855f4fba6f02c84f52298c106",
    reverseRegistryId := Hex.decode "2fd099e17a292d2bc541df474f9fafa595653848cbabb2d7a4656ec786a1969f" }

def SuinsConfig.testnet : SuinsConfig :=
  { packageId := Hex.decode "22fa05f21b1ad71442491220bb9338f7b7095fe35000ef88d5400d28523bdd93",
    registryId := Hex.decode "b120c0d55432630fce61f7854795a3463deb6e3b443cc4ae72e1282073ff56e4",
    reverseRegistryId := Hex.decode "cee9dbb070db70936c3a374439a6adb16f3ba97eac5468d2e1e6fff6ed93e465" }

/-- Derives the deterministic SuiNS `Domain` dynamic-field ObjectID from storage-order labels
(TLD first, e.g. `#["sui", "alice"]`), matching `zui/src/serve/names.zig` byte-for-byte. -/
def SuinsConfig.recordFieldId (cfg : SuinsConfig) (storageLabels : Array ByteArray) : ByteArray := Id.run do
  let mut keyBytes := pushUleb128 (ByteArray.emptyWithCapacity 128) storageLabels.size
  for l in storageLabels do
    keyBytes := pushUleb128 keyBytes l.size ++ l
  let mut typeTag := ByteArray.emptyWithCapacity 48
  typeTag := typeTag.push 7 ++ cfg.packageId
  typeTag := typeTag.push 6 ++ "domain".toUTF8
  typeTag := typeTag.push 6 ++ "Domain".toUTF8
  typeTag := typeTag.push 0
  return deriveDynamicFieldId cfg.registryId typeTag keyBytes

/-- Derives the deterministic SuiNS `Domain` dynamic-field ObjectID directly from a raw name string. -/
def SuinsConfig.domainFieldId (cfg : SuinsConfig) (rawName : String) : Option ByteArray :=
  match parseDomainLabelsBytes rawName.toUTF8 with
  | none => none
  | some dotLabels => some (cfg.recordFieldId (toStorageLabels dotLabels))

/-- Derives the deterministic SuiNS reverse-record dynamic-field ObjectID for a 32-byte Sui address. -/
def SuinsConfig.reverseFieldId (cfg : SuinsConfig) (address : ByteArray) : ByteArray :=
  deriveDynamicFieldId cfg.reverseRegistryId ((ByteArray.emptyWithCapacity 1).push 4) address

structure NameRecord where
  recordId : ByteArray
  name : String
  nftId : ByteArray
  expirationMs : UInt64
  targetAddress : Option ByteArray
  data : Array (String × String)
  deriving Inhabited

def NameRecord.isLeaf (r : NameRecord) : Bool :=
  r.expirationMs == 0

/-- Returns `true` iff a non-leaf SuiNS record with timestamp `expirationMs` is expired at `nowMs`
(live iff `expirationMs > nowMs`; expired iff `expirationMs ≤ nowMs`). -/
def isRecordExpired (expirationMs nowMs : UInt64) : Bool :=
  expirationMs <= nowMs

structure SuinsRegistry where
  entries : Array (ByteArray × NameRecord)
  reverseEntries : Array (ByteArray × String)
  deriving Inhabited

def SuinsRegistry.empty : SuinsRegistry := ⟨#[], #[]⟩

def SuinsRegistry.findRecord (reg : SuinsRegistry) (recordId : ByteArray) : Option NameRecord := Id.run do
  for e in reg.entries do
    if e.1 == recordId then
      return some e.2
  return none

def SuinsRegistry.findReverse (reg : SuinsRegistry) (reverseId : ByteArray) : Option String := Id.run do
  for e in reg.reverseEntries do
    if e.1 == reverseId then
      return some e.2
  return none

/-- Registers a SuiNS name record (and optionally its reverse mapping) in an in-memory `SuinsRegistry`. -/
def SuinsRegistry.register (reg : SuinsRegistry) (cfg : SuinsConfig) (rawName : String)
    (nftId : ByteArray) (expirationMs : UInt64) (targetAddress : Option ByteArray)
    (data : Array (String × String)) (setReverse : Bool) : Option SuinsRegistry :=
  match parseDomainLabelsBytes rawName.toUTF8 with
  | none => none
  | some dotLabels =>
    let canonical := String.fromUTF8! (joinDotBytes dotLabels)
    let rid := cfg.recordFieldId (toStorageLabels dotLabels)
    let nr : NameRecord := ⟨rid, canonical, nftId, expirationMs, targetAddress, data⟩
    let revEntries :=
      if setReverse then
        match targetAddress with
        | some addr =>
          if addr.size == 32 then
            reg.reverseEntries.push (cfg.reverseFieldId addr, canonical)
          else reg.reverseEntries
        | none => reg.reverseEntries
      else reg.reverseEntries
    some ⟨reg.entries.push (rid, nr), revEntries⟩

inductive NameLookupStatus where
  | ok (record : NameRecord)
  | invalidName (err : String)
  | notFound
  | expired
  deriving Inhabited

/-- Forward SuiNS lookup (`NameService.LookupName`): normalizes name, computes deterministic
dynamic-field ID, resolves record, checks expiration (`expirationMs > nowMs`) or parent NFT +
expiration for leaf subdomains (`expirationMs == 0`). -/
def lookupName (reg : SuinsRegistry) (cfg : SuinsConfig) (rawName : String) (nowMs : UInt64) : NameLookupStatus :=
  match parseDomainLabelsBytes rawName.toUTF8 with
  | none => .invalidName "invalid SuiNS domain"
  | some dotLabels =>
    let storageLabels := toStorageLabels dotLabels
    let rid := cfg.recordFieldId storageLabels
    match reg.findRecord rid with
    | none => .notFound
    | some rec =>
      if !rec.isLeaf then
        if isRecordExpired rec.expirationMs nowMs then .expired
        else .ok rec
      else
        if storageLabels.size <= 1 then .expired
        else
          let parentStorage : Array ByteArray := Id.run do
            let mut ps : Array ByteArray := Array.emptyWithCapacity (storageLabels.size - 1)
            for i in [0:storageLabels.size - 1] do
              ps := ps.push storageLabels[i]!
            return ps
          let pid := cfg.recordFieldId parentStorage
          match reg.findRecord pid with
          | none => .expired
          | some prec =>
            if prec.nftId == rec.nftId && !isRecordExpired prec.expirationMs nowMs then
              .ok rec
            else
              .expired

/-- Reverse SuiNS lookup (`NameService.ReverseLookupName`): looks up the reverse-registry dynamic
field for `address`, performs a forward `lookupName` (enforcing expiry), and verifies that the
resolved record's `targetAddress` points back to `address`. -/
def reverseLookupName (reg : SuinsRegistry) (cfg : SuinsConfig) (address : ByteArray) (nowMs : UInt64) : NameLookupStatus :=
  if address.size != 32 then
    .invalidName "invalid Sui address length"
  else
    let revId := cfg.reverseFieldId address
    match reg.findReverse revId with
    | none => .notFound
    | some name =>
      match lookupName reg cfg name nowMs with
      | .ok rec =>
        match rec.targetAddress with
        | some target => if target == address then .ok rec else .notFound
        | none => .notFound
      | other => other

/-- Encodes a `sui.rpc.v2.NameRecord` protobuf message (matching `zui/src/serve/names.zig`). -/
def encodeNameRecordProto (rec : NameRecord) : ByteArray := Id.run do
  let mut body :=
    Sui.RpcProto.pbString 1 (Sui.RpcProto.formatAddr rec.recordId) ++
    Sui.RpcProto.pbString 2 rec.name ++
    Sui.RpcProto.pbString 3 (Sui.RpcProto.formatAddr rec.nftId) ++
    Sui.RpcProto.pbTimestamp 4 rec.expirationMs
  match rec.targetAddress with
  | some t => body := body ++ Sui.RpcProto.pbString 5 (Sui.RpcProto.formatAddr t)
  | none => pure ()
  for e in rec.data do
    let entry :=
      (if e.1 != "" then Sui.RpcProto.pbString 1 e.1 else ByteArray.empty) ++
      (if e.2 != "" then Sui.RpcProto.pbString 2 e.2 else ByteArray.empty)
    body := body ++ Sui.RpcProto.pbMsg 6 entry
  return Sui.RpcProto.pbMsg 1 body

-- ============================================================================
-- Part 3: `SignatureVerificationService` (`verifySignatureRpc`)
-- ============================================================================

inductive SignatureIntent where
  | transactionData
  | personalMessage
  | unknown (scope : UInt8)
  deriving Inhabited

def SignatureIntent.fromName (name : String) : SignatureIntent :=
  if name == "TransactionData" then .transactionData
  else if name == "PersonalMessage" then .personalMessage
  else .unknown 0xFF

/-- 3-byte Sui intent prefix (`scope || version=0 || appId=0`), or `none` for invalid intents. -/
def intentPrefix (intent : SignatureIntent) : Option ByteArray :=
  match intent with
  | .transactionData => some ((((ByteArray.emptyWithCapacity 3).push 0).push 0).push 0)
  | .personalMessage => some ((((ByteArray.emptyWithCapacity 3).push 3).push 0).push 0)
  | .unknown _ => none

/-- BCS-encodes raw personal message bytes as `ULEB128(len) || payload`. -/
def personalMessageBcs (payload : ByteArray) : ByteArray :=
  pushUleb128 (ByteArray.emptyWithCapacity (payload.size + 5)) payload.size ++ payload

/-- Checks that `raw` is a valid BCS-encoded `PersonalMessage` (`Vec<u8>` with no trailing bytes). -/
def isValidPersonalMessageBcs (raw : ByteArray) : Bool :=
  let l := Bcs.length raw (Bcs.start 0)
  l.cur.err == 0 && l.cur.pos + l.val == raw.size

/-- Computes the intent-scoped BLAKE2b-256 signing digest `BLAKE2b-256(intent || bcsMessage)`. -/
def signingDigest (intent : SignatureIntent) (bcsMessage : ByteArray) : Option ByteArray :=
  match intentPrefix intent with
  | none => none
  | some pfx => some (Blake2b.hash256 (pfx ++ bcsMessage))

/-- Valid Sui user signature scheme flags:
`0` Ed25519, `1` Secp256k1, `2` Secp256r1, `3` MultiSig, `5` zkLogin, `6` Passkey. -/
def isValidSchemeFlag (flag : UInt8) : Bool :=
  flag == 0 || flag == 1 || flag == 2 || flag == 3 || flag == 5 || flag == 6

structure VerifySignatureRequest where
  intent : SignatureIntent
  bcsMessage : ByteArray
  signatureBytes : ByteArray
  expectedAddress : Option ByteArray
  checkAddressAliases : Bool
  aliases : Array ByteArray
  deriving Inhabited

structure VerifySignatureResponse where
  isValid : Bool
  reason : String
  derivedAddress : Option ByteArray
  addressAliasesChecked : Bool
  deriving Inhabited

private def matchesAnyAddress (target : ByteArray) (candidates : Array ByteArray) : Bool := Id.run do
  for a in candidates do
    if a == target then
      return true
  return false

/-- Verifies a Sui personal message or transaction signature across ALL Sui user signature schemes
(Ed25519, Secp256k1, Secp256r1, MultiSig, Passkey, zkLogin) via `Sui.UserSig` with intent-scoped
BLAKE2b-256 digest binding and optional address/alias verification. -/
def verifySignatureRpc (env : Sui.UserSig.Env) (req : VerifySignatureRequest) : VerifySignatureResponse :=
  match signingDigest req.intent req.bcsMessage with
  | none =>
    ⟨false, "invalid message intent", none, req.checkAddressAliases⟩
  | some digest =>
    if req.signatureBytes.size == 0 || !isValidSchemeFlag req.signatureBytes[0]! then
      ⟨false, "invalid signature scheme", none, req.checkAddressAliases⟩
    else
      let msgOk :=
        match req.intent with
        | .personalMessage => isValidPersonalMessageBcs req.bcsMessage
        | .transactionData => req.bcsMessage.size > 0 && req.bcsMessage[0]! == 0
        | .unknown _ => false
      if !msgOk then
        ⟨false, "invalid BCS message encoding", none, req.checkAddressAliases⟩
      else
        let (parseErr, parsed) := Sui.UserSig.parse req.signatureBytes
        if parseErr != 0 then
          ⟨false, s!"invalid signature: {Sui.UserSig.reasonName parseErr}", none, req.checkAddressAliases⟩
        else
          let (addrErr, derived) := Sui.UserSig.address parsed
          if addrErr != 0 then
            ⟨false, s!"invalid public key: {Sui.UserSig.reasonName addrErr}", none, req.checkAddressAliases⟩
          else
            let addrCheckOk :=
              match req.expectedAddress with
              | none => true
              | some want =>
                if want.size != 32 then false
                else if req.checkAddressAliases then
                  let authSet := if req.aliases.size > 0 then req.aliases else #[want]
                  matchesAnyAddress derived authSet
                else
                  derived == want
            if !addrCheckOk then
              ⟨false, "provided address does not match derived address", some derived, req.checkAddressAliases⟩
            else
              let verdict := Sui.UserSig.verifyParsed env parsed digest derived
              if verdict == Sui.UserSig.valid then
                ⟨true, "", some derived, req.checkAddressAliases⟩
              else
                ⟨false, s!"signature error: {Sui.UserSig.reasonName verdict}", some derived, req.checkAddressAliases⟩

/-- Encodes `sui.rpc.v2.VerifySignatureResponse` (`is_valid = 1`, `reason = 2`,
`address_aliases_checked = 3`), matching `zui/src/serve/verifysig.zig`. -/
def encodeVerifySignatureResponseProto (resp : VerifySignatureResponse) : ByteArray :=
  Sui.RpcProto.pbBool 1 resp.isValid ++
  (if resp.reason != "" then Sui.RpcProto.pbString 2 resp.reason else ByteArray.empty) ++
  (if resp.addressAliasesChecked then Sui.RpcProto.pbBool 3 true else ByteArray.empty)

end RpcDisplay
end Sui
