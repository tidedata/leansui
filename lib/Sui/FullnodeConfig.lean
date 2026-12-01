import Fast

/-!
# Drop-In `sui-node` `fullnode.yaml` Config Parser & Validator (`Sui.FullnodeConfig`)

Pure-Lean 4 YAML subset parser and `sui-node` `fullnode.yaml` configuration loader,
modeled on `zui/src/node/fullnode_yaml.zig`:

- Flat indexed YAML AST (`YamlDoc` / `YamlNode`, zero nested inductives) supporting:
  nested block mappings, block sequences (`- item`, `- key: val`, nested `- - x`),
  flow sequences (`[...]`), flow mappings (`{...}`), block scalars (`|` / `>`),
  inline `#` comments, `'...'` / `"..."` quoted strings, `null`/`~`, booleans,
  non-negative & negative integer detection, and durations (`500ms`, `30s`, `1m`, `2h`, `1d`).
- Maps all standard `sui-node` `fullnode.yaml` fields (`db-path`, `network-address`,
  `json-rpc-address`, `metrics-address`, `admin-interface-port`,
  `genesis.genesis-file-location`, `p2p-config.listen-address`, `p2p-config.seed-peers`,
  `state-archive-read-config`, `authority-store-pruning-config`,
  `checkpoint-executor-config`, `enable-index-processing`, `rpc` + TLS cert/key paths).
- Validates parsed `FullnodeConfig` into clean `RuntimeSettings`, rejecting invalid ports,
  negative retention, missing required paths, and incomplete TLS configuration.
-/

namespace Sui
namespace FullnodeConfig

-- ============================================================================
-- ASCII & Scalar Helpers (ByteArray-based, leanc & Lean 4.36.0 compatible)
-- ============================================================================

def trimSpacesBytes (b : ByteArray) : ByteArray := Id.run do
  let mut a := 0
  for _ in [0:b.size] do
    if a < b.size && b[a]! == 32 then a := a + 1 else break
  let mut e := b.size
  for _ in [0:b.size] do
    if e > a && b[e - 1]! == 32 then e := e - 1 else break
  return b.extract a e

def trimStartSpacesBytes (b : ByteArray) : ByteArray := Id.run do
  let mut a := 0
  for _ in [0:b.size] do
    if a < b.size && b[a]! == 32 then a := a + 1 else break
  return b.extract a b.size

def trimEndCharBytes (b : ByteArray) (ch : UInt8) : ByteArray := Id.run do
  let mut e := b.size
  for _ in [0:b.size] do
    if e > 0 && b[e - 1]! == ch then e := e - 1 else break
  return b.extract 0 e

def indentOfBytes (b : ByteArray) : Nat := Id.run do
  let mut i := 0
  for _ in [0:b.size] do
    if i < b.size && b[i]! == 32 then i := i + 1 else break
  return i

/-- Checks if leading whitespace contains a tab before non-comment content (YAML forbids tabs). -/
def hasTabIndent (raw : ByteArray) : Bool := Id.run do
  let mut i := 0
  let mut sawTab := false
  for _ in [0:raw.size] do
    if i < raw.size && (raw[i]! == 32 || raw[i]! == 9) then
      if raw[i]! == 9 then
        sawTab := true
      i := i + 1
    else
      break
  return sawTab && i < raw.size && raw[i]! != 35

/-- Strips a YAML `#` comment (at column 0 or preceded by space, outside quotes). -/
def stripCommentBytes (b : ByteArray) : ByteArray := Id.run do
  let mut q : UInt8 := 0
  let mut i := 0
  for _ in [0:b.size] do
    if i >= b.size then
      break
    let c := b[i]!
    if q != 0 then
      if c == 92 && q == 34 then
        i := i + 2
      else
        if c == q then
          q := 0
        i := i + 1
    else if c == 34 || c == 39 then
      q := c
      i := i + 1
    else if c == 35 && (i == 0 || b[i - 1]! == 32) then
      return b.extract 0 i
    else
      i := i + 1
  return b

def startsWith3 (b : ByteArray) (c0 c1 c2 : UInt8) : Bool :=
  b.size >= 3 && b[0]! == c0 && b[1]! == c1 && b[2]! == c2

/-- Splits `text` on `\n` into raw lines (with trailing `\r` stripped). -/
def splitLinesBytes (raw : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := #[]
  let mut start := 0
  for i in [0:raw.size] do
    if raw[i]! == 10 then
      out := out.push (trimEndCharBytes (raw.extract start i) 13)
      start := i + 1
  if start <= raw.size then
    out := out.push (trimEndCharBytes (raw.extract start raw.size) 13)
  return out

/-- Finds the position of `:` ending a mapping key (followed by space or end), outside quotes. -/
def keySplitBytes (b : ByteArray) : Option Nat := Id.run do
  let mut q : UInt8 := 0
  for i in [0:b.size] do
    let c := b[i]!
    if q != 0 then
      if c == 92 && q == 34 then
        pure ()
      else if c == q then
        q := 0
    else if (c == 34 || c == 39) && i == 0 then
      q := c
    else if c == 58 && (i + 1 == b.size || b[i + 1]! == 32) then
      return some i
  return none

/-- Unquotes single-quoted (`''` -> `'`) or double-quoted (`\n`, `\t`, `\\`, `\"`) scalars. -/
def unquoteBytes (b : ByteArray) : Option String := Id.run do
  if b.size >= 2 && b[0]! == 39 && b[b.size - 1]! == 39 then
    let mut out := ByteArray.emptyWithCapacity b.size
    let mut i := 1
    while i < b.size - 1 do
      if b[i]! == 39 && i + 1 < b.size - 1 && b[i + 1]! == 39 then
        out := out.push 39
        i := i + 2
      else
        out := out.push b[i]!
        i := i + 1
    return some (String.fromUTF8! out)
  if b.size >= 2 && b[0]! == 34 && b[b.size - 1]! == 34 then
    let mut out := ByteArray.emptyWithCapacity b.size
    let mut i := 1
    while i < b.size - 1 do
      if b[i]! == 92 && i + 1 < b.size - 1 then
        let esc := b[i + 1]!
        if esc == 110 then out := out.push 10
        else if esc == 116 then out := out.push 9
        else if esc == 48 then out := out.push 0
        else out := out.push esc
        i := i + 2
      else
        out := out.push b[i]!
        i := i + 1
    return some (String.fromUTF8! out)
  -- Reject unclosed leading quote
  if b.size >= 1 && (b[0]! == 34 || b[0]! == 39) then
    return none
  return some (String.fromUTF8! b)

def isSeqItemBytes (b : ByteArray) : Bool :=
  (b.size == 1 && b[0]! == 45) || (b.size >= 2 && b[0]! == 45 && b[1]! == 32)

/-- Parses an ASCII unsigned decimal integer (`0..9` only). -/
def parseNatAscii (s : String) : Option Nat := Id.run do
  let b := s.toUTF8
  if b.size == 0 || b.size > 19 then
    return none
  let mut acc : Nat := 0
  for i in [0:b.size] do
    let c := b[i]!
    if c < 48 || c > 57 then
      return none
    acc := acc * 10 + (c - 48).toNat
  return some acc

/-- Parses an ASCII unsigned 64-bit integer. -/
def parseUInt64Ascii (s : String) : Option UInt64 :=
  match parseNatAscii s with
  | none => none
  | some n => some n.toUInt64

/-- Checks if an ASCII string represents a negative integer (`-` followed by digits). -/
def isNegativeIntAscii (s : String) : Bool := Id.run do
  let b := s.toUTF8
  if b.size < 2 || b[0]! != 45 then
    return false
  for i in [1:b.size] do
    let c := b[i]!
    if c < 48 || c > 57 then
      return false
  return true

/-- Parses a YAML boolean (`true`/`false`). -/
def parseBoolAscii (s : String) : Option Bool :=
  if s == "true" then some true
  else if s == "false" then some false
  else none

/-- Parses a duration string into milliseconds: supports `ms`, `s`, `m`, `h`, `d`, or plain integer ms. -/
def parseDurationMs (s : String) : Option UInt64 := Id.run do
  let b := trimSpacesBytes s.toUTF8
  if b.size == 0 then
    return none
  if b.size >= 3 && b[b.size - 2]! == 109 && b[b.size - 1]! == 115 then
    -- "...ms"
    match parseNatAscii (String.fromUTF8! (b.extract 0 (b.size - 2))) with
    | some n => return some n.toUInt64
    | none => return none
  let last := b[b.size - 1]!
  if last == 115 || last == 109 || last == 104 || last == 100 then
    let prefixStr := String.fromUTF8! (b.extract 0 (b.size - 1))
    match parseNatAscii prefixStr with
    | none => return none
    | some n =>
      let mult : UInt64 :=
        if last == 115 then 1000
        else if last == 109 then 60000
        else if last == 104 then 3600000
        else 86400000
      return some (n.toUInt64 * mult)
  match parseNatAscii (String.fromUTF8! b) with
  | some n => return some n.toUInt64
  | none => return none

/-- Parses a duration string into seconds (`30s` -> 30, `1m` -> 60, `2h` -> 7200, plain integer -> secs). -/
def parseDurationSecs (s : String) : Option UInt64 := Id.run do
  let b := trimSpacesBytes s.toUTF8
  if b.size == 0 then
    return none
  let last := b[b.size - 1]!
  if last == 115 || last == 109 || last == 104 || last == 100 then
    if b.size >= 3 && b[b.size - 2]! == 109 && last == 115 then
      match parseNatAscii (String.fromUTF8! (b.extract 0 (b.size - 2))) with
      | some n => return some (n / 1000).toUInt64
      | none => return none
    match parseNatAscii (String.fromUTF8! (b.extract 0 (b.size - 1))) with
    | none => return none
    | some n =>
      let mult : UInt64 :=
        if last == 115 then 1
        else if last == 109 then 60
        else if last == 104 then 3600
        else 86400
      return some (n.toUInt64 * mult)
  match parseNatAscii (String.fromUTF8! b) with
  | some n => return some n.toUInt64
  | none => return none

-- ============================================================================
-- Flat Indexed YAML Subset Parser (100% total, zero nested inductives)
-- ============================================================================

inductive YamlKind where
  | null
  | scalar
  | seq
  | map
  deriving Inhabited, BEq

structure YamlEntry where
  key : String
  valIdx : Nat
  deriving Inhabited

structure YamlNode where
  kind : YamlKind
  text : String
  items : Array Nat
  entries : Array YamlEntry
  deriving Inhabited

def YamlNode.mkNull : YamlNode := ⟨.null, "", #[], #[]⟩
def YamlNode.mkScalar (s : String) : YamlNode := ⟨.scalar, s, #[], #[]⟩
def YamlNode.mkSeq (xs : Array Nat) : YamlNode := ⟨.seq, "", xs, #[]⟩
def YamlNode.mkMap (es : Array YamlEntry) : YamlNode := ⟨.map, "", #[], es⟩

structure YamlDoc where
  nodes : Array YamlNode
  root : Nat
  deriving Inhabited

def YamlDoc.empty : YamlDoc := ⟨#[YamlNode.mkNull], 0⟩

def YamlDoc.pushNode (d : YamlDoc) (n : YamlNode) : YamlDoc × Nat :=
  let idx := d.nodes.size
  ({ d with nodes := d.nodes.push n }, idx)

def YamlDoc.getNode (d : YamlDoc) (idx : Nat) : YamlNode :=
  if idx < d.nodes.size then d.nodes[idx]! else YamlNode.mkNull

def YamlDoc.getField (d : YamlDoc) (mapIdx : Nat) (key : String) : Option Nat := Id.run do
  let n := d.getNode mapIdx
  if n.kind != .map then
    return none
  let mut found : Option Nat := none
  for e in n.entries do
    if e.key == key then
      found := some e.valIdx
  return found

def YamlDoc.getScalar (d : YamlDoc) (idx : Nat) : Option String :=
  let n := d.getNode idx
  if n.kind == .scalar then some n.text else none

def YamlDoc.getSeq (d : YamlDoc) (idx : Nat) : Option (Array Nat) :=
  let n := d.getNode idx
  if n.kind == .seq then some n.items else none

structure YamlLine where
  indent : Nat
  text : ByteArray
  lineNo : Nat
  deriving Inhabited

structure ParseYamlResult where
  ok : Bool
  doc : YamlDoc
  errLine : Nat
  errMsg : String
  deriving Inhabited

private structure FlowState where
  doc : YamlDoc
  pos : Nat
  ok : Bool
  deriving Inhabited

private def skipFlowWs (b : ByteArray) (pos0 : Nat) : Nat := Id.run do
  let mut p := pos0
  while p < b.size && b[p]! == 32 do
    p := p + 1
  return p

private def parseFlowAtom (b : ByteArray) (st0 : FlowState) (stopColon : Bool) : FlowState × Nat := Id.run do
  if !st0.ok then
    return (st0, 0)
  let p0 := skipFlowWs b st0.pos
  if p0 >= b.size then
    return ({ st0 with ok := false }, 0)
  let c0 := b[p0]!
  if c0 == 34 || c0 == 39 then
    let q := c0
    let mut p := p0 + 1
    while p < b.size && b[p]! != q do
      if b[p]! == 92 && q == 34 then
        p := p + 2
      else
        p := p + 1
    if p >= b.size then
      return ({ st0 with ok := false }, 0)
    let raw := b.extract p0 (p + 1)
    match unquoteBytes raw with
    | none => return ({ st0 with ok := false }, 0)
    | some s =>
      let (d1, idx) := st0.doc.pushNode (YamlNode.mkScalar s)
      return (⟨d1, p + 1, true⟩, idx)
  let mut p := p0
  while p < b.size do
    let c := b[p]!
    if c == 44 || c == 93 || c == 125 || (stopColon && c == 58) then
      break
    p := p + 1
  let tok := trimSpacesBytes (b.extract p0 p)
  if tok.size == 0 then
    return ({ st0 with ok := false }, 0)
  let s := String.fromUTF8! tok
  if s == "~" || s == "null" then
    let (d1, idx) := st0.doc.pushNode YamlNode.mkNull
    return (⟨d1, p, true⟩, idx)
  let (d1, idx) := st0.doc.pushNode (YamlNode.mkScalar s)
  return (⟨d1, p, true⟩, idx)

private partial def parseFlowVal (fuel : Nat) (b : ByteArray) (st0 : FlowState) : FlowState × Nat :=
  if fuel < 1 then ({ st0 with ok := false }, 0)
  else Id.run do
    if !st0.ok then
      return (st0, 0)
    let p0 := skipFlowWs b st0.pos
    if p0 >= b.size then
      return ({ st0 with ok := false }, 0)
    let c0 := b[p0]!
    if c0 == 91 then -- '['
      let mut st : FlowState := ⟨st0.doc, skipFlowWs b (p0 + 1), true⟩
      let mut items : Array Nat := #[]
      if st.pos < b.size && b[st.pos]! == 93 then
        let (d1, idx) := st.doc.pushNode (YamlNode.mkSeq items)
        return (⟨d1, st.pos + 1, true⟩, idx)
      for _ in [0:fuel] do
        let (st1, elemIdx) := parseFlowVal (fuel - 1) b st
        if !st1.ok then
          return ({ st1 with ok := false }, 0)
        items := items.push elemIdx
        let pNext := skipFlowWs b st1.pos
        if pNext >= b.size then
          return ({ st1 with ok := false }, 0)
        if b[pNext]! == 44 then
          st := ⟨st1.doc, pNext + 1, true⟩
        else if b[pNext]! == 93 then
          let (d1, idx) := st1.doc.pushNode (YamlNode.mkSeq items)
          return (⟨d1, pNext + 1, true⟩, idx)
        else
          return ({ st1 with ok := false }, 0)
      return ({ st with ok := false }, 0)
    else if c0 == 123 then -- '{'
      let mut st : FlowState := ⟨st0.doc, skipFlowWs b (p0 + 1), true⟩
      let mut entries : Array YamlEntry := #[]
      if st.pos < b.size && b[st.pos]! == 125 then
        let (d1, idx) := st.doc.pushNode (YamlNode.mkMap entries)
        return (⟨d1, st.pos + 1, true⟩, idx)
      for _ in [0:fuel] do
        let (stK, kIdx) := parseFlowAtom b st true
        if !stK.ok then
          return ({ stK with ok := false }, 0)
        let kn := stK.doc.getNode kIdx
        if kn.kind != .scalar then
          return ({ stK with ok := false }, 0)
        let pCol := skipFlowWs b stK.pos
        if pCol >= b.size || b[pCol]! != 58 then
          return ({ stK with ok := false }, 0)
        let (stV, vIdx) := parseFlowVal (fuel - 1) b ⟨stK.doc, pCol + 1, true⟩
        if !stV.ok then
          return ({ stV with ok := false }, 0)
        entries := entries.push ⟨kn.text, vIdx⟩
        let pNext := skipFlowWs b stV.pos
        if pNext >= b.size then
          return ({ stV with ok := false }, 0)
        if b[pNext]! == 44 then
          st := ⟨stV.doc, pNext + 1, true⟩
        else if b[pNext]! == 125 then
          let (d1, idx) := stV.doc.pushNode (YamlNode.mkMap entries)
          return (⟨d1, pNext + 1, true⟩, idx)
        else
          return ({ stV with ok := false }, 0)
      return ({ st with ok := false }, 0)
    else
      return parseFlowAtom b ⟨st0.doc, p0, true⟩ false

private structure BlockState where
  doc : YamlDoc
  lines : Array YamlLine
  pos : Nat
  ok : Bool
  errLine : Nat
  errMsg : String
  deriving Inhabited

private def BlockState.failAt (st : BlockState) (msg : String) : BlockState :=
  let ln :=
    if st.pos < st.lines.size then st.lines[st.pos]!.lineNo
    else if st.lines.size > 0 then st.lines[st.lines.size - 1]!.lineNo
    else 0
  { st with ok := false, errLine := ln, errMsg := msg }

private def parseInlineValue (st0 : BlockState) (rest : ByteArray) (indent : Nat) : BlockState × Nat := Id.run do
  if !st0.ok || rest.size == 0 then
    let (d1, idx) := st0.doc.pushNode YamlNode.mkNull
    return ({ st0 with doc := d1 }, idx)
  let c0 := rest[0]!
  if c0 == 91 || c0 == 123 then
    let (fst, idx) := parseFlowVal (rest.size + 4) rest ⟨st0.doc, 0, true⟩
    if !fst.ok || skipFlowWs rest fst.pos != rest.size then
      return (st0.failAt "invalid flow collection", 0)
    return ({ st0 with doc := fst.doc }, idx)
  if c0 == 124 || c0 == 62 then -- '|' or '>'
    let mut p := st0.pos
    let mut out := ByteArray.emptyWithCapacity 64
    let sep : UInt8 := if c0 == 124 then 10 else 32
    while p < st0.lines.size && st0.lines[p]!.indent > indent do
      if out.size > 0 then
        out := out.push sep
      out := out ++ st0.lines[p]!.text
      p := p + 1
    let (d1, idx) := st0.doc.pushNode (YamlNode.mkScalar (String.fromUTF8! out))
    return ({ st0 with doc := d1, pos := p }, idx)
  if c0 == 38 || c0 == 42 || c0 == 33 then -- '&', '*', '!'
    return (st0.failAt "anchors/aliases/tags are not supported", 0)
  let rawStr := String.fromUTF8! rest
  if rawStr == "~" || rawStr == "null" then
    let (d1, idx) := st0.doc.pushNode YamlNode.mkNull
    return ({ st0 with doc := d1 }, idx)
  match unquoteBytes rest with
  | none => return (st0.failAt "unclosed quoted scalar", 0)
  | some s =>
    let (d1, idx) := st0.doc.pushNode (YamlNode.mkScalar s)
    return ({ st0 with doc := d1 }, idx)

private partial def parseBlock (fuel : Nat) (st0 : BlockState) (indent : Nat) (firstMapText : Option ByteArray) : BlockState × Nat :=
  if fuel < 1 then (st0.failAt "YAML nesting depth exceeded", 0)
  else Id.run do
    if !st0.ok then
      return (st0, 0)
    let isSeq :=
      match firstMapText with
      | some _ => false
      | none =>
        if st0.pos < st0.lines.size then isSeqItemBytes st0.lines[st0.pos]!.text
        else false
    if isSeq then
      let mut st := st0
      let mut items : Array Nat := #[]
      for _ in [0:fuel] do
        if !st.ok || st.pos >= st.lines.size then
          break
        let l := st.lines[st.pos]!
        if l.indent < indent then
          break
        if l.indent > indent then
          return (st.failAt "unexpected indentation in sequence", 0)
        if !isSeqItemBytes l.text then
          break
        let afterDash := l.text.extract 1 l.text.size
        let rest := trimStartSpacesBytes afterDash
        if rest.size == 0 then
          st := { st with pos := st.pos + 1 }
          if st.pos < st.lines.size && st.lines[st.pos]!.indent > indent then
            let (st1, idx) := parseBlock (fuel - 1) st st.lines[st.pos]!.indent none
            st := st1
            items := items.push idx
          else
            let (d1, idx) := st.doc.pushNode YamlNode.mkNull
            st := { st with doc := d1 }
            items := items.push idx
        else
          let col := indent + (l.text.size - rest.size)
          if isSeqItemBytes rest then
            let updatedLine : YamlLine := ⟨col, rest, l.lineNo⟩
            let stMod := { st with lines := st.lines.set! st.pos updatedLine }
            let (st1, idx) := parseBlock (fuel - 1) stMod col none
            st := st1
            items := items.push idx
          else
            let c0 := rest[0]!
            let startsInlineMap :=
              (keySplitBytes rest).isSome && c0 != 34 && c0 != 39 && c0 != 91 && c0 != 123
            if startsInlineMap then
              let (st1, idx) := parseBlock (fuel - 1) st col (some rest)
              st := st1
              items := items.push idx
            else
              let stAdv := { st with pos := st.pos + 1 }
              let (st1, idx) := parseInlineValue stAdv rest indent
              st := st1
              items := items.push idx
      if !st.ok then
        return (st, 0)
      let (d1, idx) := st.doc.pushNode (YamlNode.mkSeq items)
      return ({ st with doc := d1 }, idx)
    else
      let mut st := st0
      let mut entries : Array YamlEntry := #[]
      let mut pending := firstMapText
      for _ in [0:fuel] do
        if !st.ok then
          break
        let mut lineText := ByteArray.empty
        match pending with
        | some txt =>
          lineText := txt
          pending := none
        | none =>
          if st.pos >= st.lines.size then
            break
          let l := st.lines[st.pos]!
          if l.indent < indent then
            break
          if l.indent > indent then
            return (st.failAt "unexpected indentation in mapping", 0)
          if isSeqItemBytes l.text then
            break
          lineText := l.text
        match keySplitBytes lineText with
        | none => return (st.failAt "expected mapping key ':'", 0)
        | some ks =>
          let rawKey := trimSpacesBytes (lineText.extract 0 ks)
          match unquoteBytes rawKey with
          | none => return (st.failAt "invalid quoted mapping key", 0)
          | some key =>
            let rest := trimSpacesBytes (lineText.extract (ks + 1) lineText.size)
            st := { st with pos := st.pos + 1 }
            let mut valIdx : Nat := 0
            if rest.size == 0 then
              if st.pos < st.lines.size then
                let nl := st.lines[st.pos]!
                if nl.indent > indent then
                  let (st1, idx) := parseBlock (fuel - 1) st nl.indent none
                  st := st1
                  valIdx := idx
                else if nl.indent == indent && isSeqItemBytes nl.text then
                  let (st1, idx) := parseBlock (fuel - 1) st indent none
                  st := st1
                  valIdx := idx
                else
                  let (d1, idx) := st.doc.pushNode YamlNode.mkNull
                  st := { st with doc := d1 }
                  valIdx := idx
              else
                let (d1, idx) := st.doc.pushNode YamlNode.mkNull
                st := { st with doc := d1 }
                valIdx := idx
            else
              let (st1, idx) := parseInlineValue st rest indent
              st := st1
              valIdx := idx
            if !st.ok then
              return (st, 0)
            entries := entries.push ⟨key, valIdx⟩
      if !st.ok then
        return (st, 0)
      let (d1, idx) := st.doc.pushNode (YamlNode.mkMap entries)
      return ({ st with doc := d1 }, idx)

/-- Parses a YAML text document into a flat `YamlDoc`. Deterministic and total. -/
def parseYaml (text : String) : ParseYamlResult := Id.run do
  let rawLines := splitLinesBytes text.toUTF8
  let mut lines : Array YamlLine := #[]
  for i in [0:rawLines.size] do
    let lineNo := i + 1
    let raw := rawLines[i]!
    if startsWith3 raw 45 45 45 || startsWith3 raw 46 46 46 then
      continue
    if hasTabIndent raw then
      return ⟨false, YamlDoc.empty, lineNo, s!"line {lineNo}: tabs are not allowed in YAML indentation"⟩
    let body := trimEndCharBytes (stripCommentBytes raw) 32
    let ind := indentOfBytes body
    if ind == body.size then
      continue
    lines := lines.push ⟨ind, body.extract ind body.size, lineNo⟩
  if lines.size == 0 then
    return ⟨true, YamlDoc.empty, 0, ""⟩
  let fuel := lines.size * 4 + 8
  let st0 : BlockState := ⟨⟨#[], 0⟩, lines, 0, true, 0, ""⟩
  let (st1, rootIdx) := parseBlock fuel st0 lines[0]!.indent none
  if !st1.ok then
    return ⟨false, YamlDoc.empty, st1.errLine, st1.errMsg⟩
  if st1.pos != lines.size then
    let stFail := st1.failAt "unexpected trailing YAML line"
    return ⟨false, YamlDoc.empty, stFail.errLine, stFail.errMsg⟩
  return ⟨true, { st1.doc with root := rootIdx }, 0, ""⟩

-- ============================================================================
-- Address, Port & Multiaddr Helpers
-- ============================================================================

/-- True iff `port` is a valid TCP/UDP port number (`1..65535`). -/
def validatePort (port : Nat) : Bool :=
  port >= 1 && port <= 65535

/-- Parses `HOST:PORT` or `[IPV6]:PORT`, returning `(host, port)` only if `host` is non-empty
and `1 <= port <= 65535`. -/
def parseHostPort (addr : String) : Option (String × Nat) := Id.run do
  let b := trimSpacesBytes addr.toUTF8
  if b.size < 3 then
    return none
  if b[0]! == 91 then -- '[ipv6]:port'
    let mut closeIdx : Option Nat := none
    for i in [1:b.size] do
      if b[i]! == 93 then
        closeIdx := some i
        break
    match closeIdx with
    | none => return none
    | some ci =>
      if ci <= 1 || ci + 2 >= b.size || b[ci + 1]! != 58 then
        return none
      let host := String.fromUTF8! (b.extract 1 ci)
      let portStr := String.fromUTF8! (b.extract (ci + 2) b.size)
      match parseNatAscii portStr with
      | some p => if validatePort p then return some (host, p) else return none
      | none => return none
  else
    let mut colonIdx : Option Nat := none
    for i in [0:b.size] do
      if b[i]! == 58 then
        colonIdx := some i
    match colonIdx with
    | none => return none
    | some ci =>
      if ci == 0 || ci + 1 >= b.size then
        return none
      let host := String.fromUTF8! (b.extract 0 ci)
      let portStr := String.fromUTF8! (b.extract (ci + 1) b.size)
      match parseNatAscii portStr with
      | some p => if validatePort p then return some (host, p) else return none
      | none => return none

/-- Converts a multiaddr (`/dns/HOST/udp/PORT`, `/ip4/A/udp/PORT`, `/ip6/A/udp/PORT`, or tcp)
into `HOST:PORT` (`[A]:PORT` for IPv6), matching `fullnode_yaml.zig`. -/
def multiaddrToHostPort (m : String) : Option String := Id.run do
  let b := m.toUTF8
  let mut parts : Array String := #[]
  let mut start := 0
  for i in [0:b.size] do
    if b[i]! == 47 then
      if i > start then
        parts := parts.push (String.fromUTF8! (b.extract start i))
      start := i + 1
  if start < b.size then
    parts := parts.push (String.fromUTF8! (b.extract start b.size))
  if parts.size < 4 then
    return none
  let proto := parts[0]!
  let host := parts[1]!
  let transport := parts[2]!
  let portStr := parts[3]!
  if transport != "udp" && transport != "tcp" then
    return none
  match parseNatAscii portStr with
  | none => return none
  | some p =>
    if !validatePort p then
      return none
    if proto == "ip6" then
      return some ("[" ++ host ++ "]:" ++ portStr)
    if proto == "dns" || proto == "dns4" || proto == "dns6" || proto == "ip4" then
      return some (host ++ ":" ++ portStr)
    return none

-- ============================================================================
-- sui-node `fullnode.yaml` Configuration Types & Mapping
-- ============================================================================

def defaultJsonRpcAddress : String := "0.0.0.0:9000"
def defaultHttpsAddress : String := "0.0.0.0:9443"
def defaultMetricsAddress : String := "127.0.0.1:9184"
def defaultP2pListenAddress : String := "0.0.0.0:8084"
def defaultDbPath : String := "/opt/sui/db"
def defaultGenesisPath : String := "/opt/sui/config/genesis.blob"
def defaultNetworkAddress : String := "/ip4/0.0.0.0/tcp/8080/http"
def defaultAdminPort : Nat := 1337
def keepAllEpochs : UInt64 := 0xFFFFFFFF

structure ConfigNote where
  isWarn : Bool
  text : String
  deriving Inhabited

structure SeedPeer where
  address : String
  peerId : Option String
  hostPort : Option String
  deriving Inhabited

structure P2pConfig where
  listenAddress : String
  externalAddress : Option String
  seedPeers : Array SeedPeer
  excessiveMessageSize : Option UInt64
  accessType : Option String
  deriving Inhabited

structure PruningConfig where
  numEpochsToRetain : Option UInt64
  numEpochsToRetainForCheckpoints : Option UInt64
  hasNegativeRetention : Bool
  deriving Inhabited

structure StateArchiveConfig where
  ingestionUrl : String
  concurrency : Option UInt64
  useForPruningWatermark : Bool
  deriving Inhabited

structure CheckpointExecutorConfig where
  checkpointExecutionMaxConcurrency : Option UInt64
  localExecutionTimeoutMs : Option UInt64
  dataIngestionDir : Option String
  deriving Inhabited

structure RpcTlsConfig where
  enabled : Bool
  httpsAddress : String
  certPath : Option String
  keyPath : Option String
  deriving Inhabited

structure RpcConfig where
  enableIndexing : Bool
  grpcTimeoutMs : Option UInt64
  maxConnectionAgeSecs : Option UInt64
  maxConnectionAgeGraceSecs : Option UInt64
  subscriptionWatermarkInterval : Option UInt64
  subscriptionMaxSubscribers : Option UInt64
  tls : RpcTlsConfig
  httpAddress : Option String := none
  enableValidatorRpc : Bool := false
  deriving Inhabited

structure FullnodeConfig where
  dbPath : String
  networkAddress : String
  jsonRpcAddress : String
  metricsAddress : String
  adminInterfacePort : Nat
  genesisFileLocation : String
  p2pConfig : P2pConfig
  stateArchiveReadConfig : Array StateArchiveConfig
  pruningConfig : PruningConfig
  checkpointExecutorConfig : CheckpointExecutorConfig
  enableIndexProcessing : Bool
  enableDbSyncToDisk : Bool
  devInspectDisabled : Option Bool
  rpc : RpcConfig
  notes : Array ConfigNote
  parseErrors : Array String
  deriving Inhabited

def FullnodeConfig.defaults : FullnodeConfig :=
  { dbPath := defaultDbPath,
    networkAddress := defaultNetworkAddress,
    jsonRpcAddress := defaultJsonRpcAddress,
    metricsAddress := defaultMetricsAddress,
    adminInterfacePort := defaultAdminPort,
    genesisFileLocation := defaultGenesisPath,
    p2pConfig := ⟨defaultP2pListenAddress, none, #[], none, none⟩,
    stateArchiveReadConfig := #[],
    pruningConfig := ⟨none, none, false⟩,
    checkpointExecutorConfig := ⟨none, none, none⟩,
    enableIndexProcessing := false,
    enableDbSyncToDisk := false,
    devInspectDisabled := none,
    rpc := ⟨false, none, none, none, none, none, ⟨false, defaultHttpsAddress, none, none⟩, none, false⟩,
    notes := #[],
    parseErrors := #[] }

structure FullnodeConfigResult where
  ok : Bool
  config : FullnodeConfig
  error : String
  deriving Inhabited

private def parseSeedPeers (doc : YamlDoc) (seqIdx : Nat) : Array SeedPeer := Id.run do
  let mut out : Array SeedPeer := #[]
  match doc.getSeq seqIdx with
  | none => return out
  | some items =>
    for itemIdx in items do
      let addr :=
        match doc.getField itemIdx "address" with
        | some ai =>
          match doc.getScalar ai with
          | some s => s
          | none => ""
        | none => ""
      let peerId :=
        match doc.getField itemIdx "peer-id" with
        | some pi => doc.getScalar pi
        | none => none
      if addr != "" then
        out := out.push ⟨addr, peerId, multiaddrToHostPort addr⟩
    return out

private def parseArchiveEntries (doc : YamlDoc) (idx : Nat) : Array StateArchiveConfig := Id.run do
  let node := doc.getNode idx
  let itemIdxs : Array Nat :=
    if node.kind == .seq then node.items
    else if node.kind == .map then #[idx]
    else #[]
  let mut out : Array StateArchiveConfig := #[]
  for itemIdx in itemIdxs do
    let url :=
      match doc.getField itemIdx "ingestion-url" with
      | some ui =>
        match doc.getScalar ui with
        | some s => s
        | none => ""
      | none => ""
    let conc :=
      match doc.getField itemIdx "concurrency" with
      | some ci =>
        match doc.getScalar ci with
        | some s => parseUInt64Ascii s
        | none => none
      | none => none
    let wm :=
      match doc.getField itemIdx "use-for-pruning-watermark" with
      | some wi =>
        match doc.getScalar wi with
        | some s =>
          match parseBoolAscii s with
          | some b => b
          | none => false
        | none => false
      | none => false
    if url != "" then
      out := out.push ⟨url, conc, wm⟩
  return out

/-- Converts a parsed `YamlDoc` into a `FullnodeConfig`, preserving `FullnodeConfig.defaults`
for all unspecified keys. -/
def fromYamlDoc (doc : YamlDoc) : FullnodeConfig := Id.run do
  let rootNode := doc.getNode doc.root
  if rootNode.kind == .null then
    return FullnodeConfig.defaults
  if rootNode.kind != .map then
    return { FullnodeConfig.defaults with
      notes := #[⟨true, "fullnode.yaml root is not a mapping"⟩] }
  let mut cfg := FullnodeConfig.defaults
  for entry in rootNode.entries do
    let k := entry.key
    let vi := entry.valIdx
    let vn := doc.getNode vi
    if k == "db-path" then
      match doc.getScalar vi with
      | some s => cfg := { cfg with dbPath := s }
      | none => cfg := { cfg with parseErrors := cfg.parseErrors.push "db-path: expected string" }
    else if k == "network-address" then
      match doc.getScalar vi with
      | some s =>
        cfg := { cfg with
          networkAddress := s,
          notes := cfg.notes.push ⟨false, "network-address: validator network address (fullnode ignores listen)"⟩ }
      | none => pure ()
    else if k == "json-rpc-address" then
      match doc.getScalar vi with
      | some s => cfg := { cfg with jsonRpcAddress := s }
      | none => cfg := { cfg with parseErrors := cfg.parseErrors.push "json-rpc-address: expected string" }
    else if k == "metrics-address" then
      match doc.getScalar vi with
      | some s => cfg := { cfg with metricsAddress := s }
      | none => cfg := { cfg with parseErrors := cfg.parseErrors.push "metrics-address: expected string" }
    else if k == "admin-interface-port" then
      match doc.getScalar vi with
      | some s =>
        match parseNatAscii s with
        | some p => cfg := { cfg with adminInterfacePort := p }
        | none => cfg := { cfg with adminInterfacePort := 0, parseErrors := cfg.parseErrors.push s!"admin-interface-port: invalid port '{s}'" }
      | none => cfg := { cfg with adminInterfacePort := 0, parseErrors := cfg.parseErrors.push "admin-interface-port: expected integer" }
    else if k == "genesis" then
      match doc.getField vi "genesis-file-location" with
      | some gi =>
        match doc.getScalar gi with
        | some s => cfg := { cfg with genesisFileLocation := s }
        | none => cfg := { cfg with parseErrors := cfg.parseErrors.push "genesis.genesis-file-location: expected string" }
      | none => pure ()
    else if k == "p2p-config" then
      let mut p2p := cfg.p2pConfig
      match doc.getField vi "listen-address" with
      | some li =>
        match doc.getScalar li with
        | some s => p2p := { p2p with listenAddress := s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "external-address" with
      | some ei =>
        match doc.getScalar ei with
        | some s => p2p := { p2p with externalAddress := some s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "seed-peers" with
      | some si => p2p := { p2p with seedPeers := parseSeedPeers doc si }
      | none => pure ()
      match doc.getField vi "excessive-message-size" with
      | some mi =>
        match doc.getScalar mi with
        | some s => p2p := { p2p with excessiveMessageSize := parseUInt64Ascii s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "discovery" with
      | some di =>
        match doc.getField di "access-type" with
        | some ai =>
          match doc.getScalar ai with
          | some s => p2p := { p2p with accessType := some s }
          | none => pure ()
        | none => pure ()
      | none => pure ()
      cfg := { cfg with p2pConfig := p2p }
    else if k == "state-archive-read-config" then
      cfg := { cfg with stateArchiveReadConfig := parseArchiveEntries doc vi }
    else if k == "authority-store-pruning-config" then
      let mut pr := cfg.pruningConfig
      match doc.getField vi "num-epochs-to-retain" with
      | some oi =>
        match doc.getScalar oi with
        | some s =>
          if isNegativeIntAscii s then
            pr := { pr with hasNegativeRetention := true }
            cfg := { cfg with parseErrors := cfg.parseErrors.push s!"num-epochs-to-retain: negative value '{s}'" }
          else
            match parseUInt64Ascii s with
            | some n => pr := { pr with numEpochsToRetain := some n }
            | none => cfg := { cfg with parseErrors := cfg.parseErrors.push s!"num-epochs-to-retain: invalid integer '{s}'" }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "num-epochs-to-retain-for-checkpoints" with
      | some ci =>
        match doc.getScalar ci with
        | some s =>
          if isNegativeIntAscii s then
            pr := { pr with hasNegativeRetention := true }
            cfg := { cfg with parseErrors := cfg.parseErrors.push s!"num-epochs-to-retain-for-checkpoints: negative value '{s}'" }
          else
            match parseUInt64Ascii s with
            | some n => pr := { pr with numEpochsToRetainForCheckpoints := some n }
            | none => cfg := { cfg with parseErrors := cfg.parseErrors.push s!"num-epochs-to-retain-for-checkpoints: invalid integer '{s}'" }
        | none => pure ()
      | none => pure ()
      cfg := { cfg with pruningConfig := pr }
    else if k == "checkpoint-executor-config" then
      let mut ce := cfg.checkpointExecutorConfig
      match doc.getField vi "checkpoint-execution-max-concurrency" with
      | some ci =>
        match doc.getScalar ci with
        | some s => ce := { ce with checkpointExecutionMaxConcurrency := parseUInt64Ascii s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "local-execution-timeout-sec" with
      | some ti =>
        match doc.getScalar ti with
        | some s =>
          match parseDurationSecs s with
          | some secs => ce := { ce with localExecutionTimeoutMs := some (secs * 1000) }
          | none => pure ()
        | none => pure ()
      | none => pure ()
      match doc.getField vi "local-execution-timeout" with
      | some ti =>
        match doc.getScalar ti with
        | some s => ce := { ce with localExecutionTimeoutMs := parseDurationMs s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "data-ingestion-dir" with
      | some di => ce := { ce with dataIngestionDir := doc.getScalar di }
      | none => pure ()
      cfg := { cfg with checkpointExecutorConfig := ce }
    else if k == "enable-index-processing" then
      match doc.getScalar vi with
      | some s =>
        match parseBoolAscii s with
        | some b => cfg := { cfg with enableIndexProcessing := b }
        | none => cfg := { cfg with notes := cfg.notes.push ⟨true, s!"enable-index-processing: invalid bool '{s}'"⟩ }
      | none => pure ()
    else if k == "enable-db-sync-to-disk" then
      match doc.getScalar vi with
      | some s =>
        match parseBoolAscii s with
        | some b => cfg := { cfg with enableDbSyncToDisk := b }
        | none => pure ()
      | none => pure ()
    else if k == "dev-inspect-disabled" then
      match doc.getScalar vi with
      | some s =>
        match parseBoolAscii s with
        | some b => cfg := { cfg with devInspectDisabled := some b }
        | none => pure ()
      | none => pure ()
    else if k == "rpc" then
      let mut rpc := cfg.rpc
      match doc.getField vi "enable-indexing" with
      | some ei =>
        match doc.getScalar ei with
        | some s =>
          match parseBoolAscii s with
          | some b => rpc := { rpc with enableIndexing := b }
          | none => pure ()
        | none => pure ()
      | none => pure ()
      match doc.getField vi "http-address" with
      | some hi =>
        match doc.getScalar hi with
        | some s => rpc := { rpc with httpAddress := some s }
        | none => cfg := { cfg with parseErrors := cfg.parseErrors.push "rpc.http-address: expected string" }
      | none => pure ()
      match doc.getField vi "enable-validator-rpc" with
      | some vi2 =>
        match doc.getScalar vi2 with
        | some s =>
          match parseBoolAscii s with
          | some b =>
            rpc := { rpc with enableValidatorRpc := b }
            cfg := { cfg with notes := cfg.notes.push ⟨false, "rpc.enable-validator-rpc: validator only; ignored"⟩ }
          | none => pure ()
        | none => pure ()
      | none => pure ()
      match doc.getField vi "grpc-timeout-ms" with
      | some gi =>
        match doc.getScalar gi with
        | some s => rpc := { rpc with grpcTimeoutMs := parseDurationMs s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "max-connection-age-secs" with
      | some mi =>
        match doc.getScalar mi with
        | some s => rpc := { rpc with maxConnectionAgeSecs := parseDurationSecs s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "max-connection-age-grace-secs" with
      | some mi =>
        match doc.getScalar mi with
        | some s => rpc := { rpc with maxConnectionAgeGraceSecs := parseDurationSecs s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "subscription-watermark-interval" with
      | some wi =>
        match doc.getScalar wi with
        | some s => rpc := { rpc with subscriptionWatermarkInterval := parseUInt64Ascii s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "subscription-max-subscribers" with
      | some si =>
        match doc.getScalar si with
        | some s => rpc := { rpc with subscriptionMaxSubscribers := parseUInt64Ascii s }
        | none => pure ()
      | none => pure ()
      let mut tls := rpc.tls
      match doc.getField vi "https-address" with
      | some hi =>
        match doc.getScalar hi with
        | some s => tls := { tls with httpsAddress := s }
        | none => pure ()
      | none => pure ()
      match doc.getField vi "tls" with
      | some ti =>
        let cert :=
          match doc.getField ti "cert" with
          | some ci => doc.getScalar ci
          | none => none
        let key :=
          match doc.getField ti "key" with
          | some ki => doc.getScalar ki
          | none => none
        tls := { tls with enabled := true, certPath := cert, keyPath := key }
      | none => pure ()
      rpc := { rpc with tls := tls }
      cfg := { cfg with rpc := rpc }
    else
      if vn.kind != .null then
        cfg := { cfg with notes := cfg.notes.push ⟨false, s!"{k}: ignored by lean-sui fullnode"⟩ }
  return cfg

/-- Parses a `fullnode.yaml` text document into a `FullnodeConfig`. -/
def parseFullnodeYaml (yamlText : String) : FullnodeConfigResult :=
  let parsed := parseYaml yamlText
  if !parsed.ok then
    ⟨false, FullnodeConfig.defaults, parsed.errMsg⟩
  else
    ⟨true, fromYamlDoc parsed.doc, ""⟩

-- ============================================================================
-- Validation & Runtime Settings Conversion
-- ============================================================================

structure RuntimeSettings where
  dbPath : String
  genesisPath : String
  rpcHost : String
  rpcPort : Nat
  metricsHost : String
  metricsPort : Nat
  adminPort : Nat
  p2pListenHost : String
  p2pListenPort : Nat
  seedPeers : Array SeedPeer
  checkpointRetentionEpochs : UInt64
  objectRetentionEpochs : Option UInt64
  archiveUrl : Option String
  tlsEnabled : Bool
  httpsHost : String
  httpsPort : Nat
  tlsCertPath : Option String
  tlsKeyPath : Option String
  enableRpcIndexing : Bool
  grpcTimeoutMs : Option UInt64
  enableIndexProcessing : Bool
  deriving Inhabited

structure ValidateResult where
  ok : Bool
  errors : Array String
  settings : Option RuntimeSettings
  deriving Inhabited

/-- Computes effective checkpoint retention epochs matching `sui-node` / `fullnode_yaml.zig`
(minimum 2 when set, `0xFFFFFFFF` = keep forever when unset). -/
def effectiveCheckpointRetention (p : PruningConfig) : UInt64 :=
  match p.numEpochsToRetainForCheckpoints with
  | none => keepAllEpochs
  | some c => if c < 2 then 2 else c

/-- Effective HTTP/gRPC RPC bind address (`sui-node 1.85.1` / `fullnode_yaml.zig`):
`rpc.http-address` takes strict precedence over legacy `json-rpc-address`. -/
def effectiveRpcAddress (cfg : FullnodeConfig) : String :=
  match cfg.rpc.httpAddress with
  | some s => s
  | none => cfg.jsonRpcAddress

/-- Validates `FullnodeConfig` and converts it into clean `RuntimeSettings`.
Rejects empty `dbPath` / `genesisFileLocation`, out-of-range ports (`not in 1..65535`),
negative retention, parse errors, and incomplete TLS configuration. -/
def validate (cfg : FullnodeConfig) : ValidateResult :=
  let errs0 := cfg.parseErrors
  let errs1 := if cfg.dbPath == "" then errs0.push "db-path must not be empty" else errs0
  let errs2 := if cfg.genesisFileLocation == "" then errs1.push "genesis-file-location must not be empty" else errs1
  let errs3 := if !validatePort cfg.adminInterfacePort then errs2.push "admin-interface-port must be in 1..65535" else errs2
  let errs4 := if cfg.pruningConfig.hasNegativeRetention then errs3.push "retention epochs must not be negative" else errs3
  let rpcHp := parseHostPort (effectiveRpcAddress cfg)
  let errs5 := if rpcHp.isNone then errs4.push "rpc.http-address / json-rpc-address must be valid host:port" else errs4
  let metricsHp := parseHostPort cfg.metricsAddress
  let errs6 := if metricsHp.isNone then errs5.push "metrics-address must be valid host:port" else errs5
  let p2pHp := parseHostPort cfg.p2pConfig.listenAddress
  let errs7 := if p2pHp.isNone then errs6.push "p2p-config.listen-address must be valid host:port" else errs6
  let httpsHp := if cfg.rpc.tls.enabled then parseHostPort cfg.rpc.tls.httpsAddress else some ("0.0.0.0", 9443)
  let tlsCertOk :=
    if !cfg.rpc.tls.enabled then true
    else
      match cfg.rpc.tls.certPath, cfg.rpc.tls.keyPath with
      | some c, some k => c != "" && k != ""
      | _, _ => false
  let errs8 := if !tlsCertOk then errs7.push "rpc.tls requires non-empty cert and key paths" else errs7
  let errs9 := if cfg.rpc.tls.enabled && httpsHp.isNone then errs8.push "rpc.https-address must be valid host:port" else errs8
  if errs9.size != 0 then
    ⟨false, errs9, none⟩
  else
    match rpcHp, metricsHp, p2pHp, httpsHp with
    | some (rHost, rPort), some (mHost, mPort), some (pHost, pPort), some (hHost, hPort) =>
      let archiveUrl :=
        if cfg.stateArchiveReadConfig.size > 0 then some cfg.stateArchiveReadConfig[0]!.ingestionUrl
        else none
      let s : RuntimeSettings := {
        dbPath := cfg.dbPath,
        genesisPath := cfg.genesisFileLocation,
        rpcHost := rHost,
        rpcPort := rPort,
        metricsHost := mHost,
        metricsPort := mPort,
        adminPort := cfg.adminInterfacePort,
        p2pListenHost := pHost,
        p2pListenPort := pPort,
        seedPeers := cfg.p2pConfig.seedPeers,
        checkpointRetentionEpochs := effectiveCheckpointRetention cfg.pruningConfig,
        objectRetentionEpochs := cfg.pruningConfig.numEpochsToRetain,
        archiveUrl := archiveUrl,
        tlsEnabled := cfg.rpc.tls.enabled,
        httpsHost := hHost,
        httpsPort := hPort,
        tlsCertPath := cfg.rpc.tls.certPath,
        tlsKeyPath := cfg.rpc.tls.keyPath,
        enableRpcIndexing := cfg.rpc.enableIndexing,
        grpcTimeoutMs := cfg.rpc.grpcTimeoutMs,
        enableIndexProcessing := cfg.enableIndexProcessing
      }
      ⟨true, #[], some s⟩
    | _, _, _, _ => ⟨false, errs9.push "invalid address", none⟩

end FullnodeConfig
end Sui
