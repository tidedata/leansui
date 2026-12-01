import Sui.FactsObj
import Move.Format

/-!
# Op 28: Move function signatures from a verified package's own bytecode

WalrusOS builds transactions locally (no server simulation), so the SDK needs every Move call's
parameter types (pure encodings, `&` / `&mut`). They are read here from the package object the
caller had verified (or proves in this call, `Obj` tag 1), never from a server's
`getMoveFunction` answer.

What is decided here:

* the object is a package (`Data::Package`), its contents a strict `MovePackage` (the whole
  object was validated by `Sui.parseObjectBcs`, the same strict reader the light verifier uses);
* the module is the `module_map` entry with exactly that name, and its bytes deserialize and
  bounds-check as a Move module (`Move.Format.deserialize`, the port of Mysten's
  `CompiledModule::deserialize_with_config`), and its self name is that name;
* the function is the module's own definition (handle in the self module) with exactly that name;
* the signature: visibility, `entry`, each type parameter's abilities, each parameter and return
  type in the SDK's `OpenSignature` shape (reference kind and body; a `signer` or a reference
  inside another type has no body form and is `unknown`, as the SDK has it).

Encoding: `docs/FACTS.md` (op 28).
-/

namespace Facts.Pkg

open Facts Move.Format

/-- `(name, module bytes)` of a validated `MovePackage { id, version, module_map, ... }`. -/
def moduleMap (pkg : ByteArray) : Option (Array (ByteArray × ByteArray)) := Id.run do
  let n := Bcs.length pkg (Bcs.start 40)
  if n.cur.err != 0 then return none
  let mut c := n.cur
  let mut out : Array (ByteArray × ByteArray) := #[]
  for _ in [0:n.val] do
    let kl := Bcs.length pkg c
    if kl.cur.err != 0 || kl.cur.pos + kl.val > pkg.size then return none
    let key := pkg.extract kl.cur.pos (kl.cur.pos + kl.val)
    let vc := Bcs.start (kl.cur.pos + kl.val)
    let vl := Bcs.length pkg vc
    if vl.cur.err != 0 || vl.cur.pos + vl.val > pkg.size then return none
    out := out.push (key, pkg.extract vl.cur.pos (vl.cur.pos + vl.val))
    c := Bcs.start (vl.cur.pos + vl.val)
  return some out

/-- Request bytes as text for a message (not UTF-8: a placeholder). -/
def asText (b : ByteArray) : String := if utf8Ok b then String.fromUTF8! b else "<not UTF-8>"

def findModule (mods : Array (ByteArray × ByteArray)) (name : ByteArray) : Option ByteArray := Id.run do
  for p in mods do
    if sameBytes p.1 name then return some p.2
  return none

/-- Body tags of the output (`docs/FACTS.md`). -/
def bodyTag (t : Nat) : Nat :=
  if t == TokenTag.bool then 1
  else if t == TokenTag.u8 then 2
  else if t == TokenTag.u16 then 3
  else if t == TokenTag.u32 then 4
  else if t == TokenTag.u64 then 5
  else if t == TokenTag.u128 then 6
  else if t == TokenTag.u256 then 7
  else if t == TokenTag.address then 8
  else 0

/-- `0x<address>::<module>::<name>` of datatype handle `h`. -/
def datatypeName (m : CompiledModule) (h : Nat) : Option String :=
  if h < m.datatypeHandles.size then
    let d := m.datatypeHandles[h]!
    if d.module < m.moduleHandles.size then
      let mh := m.moduleHandles[d.module]!
      if mh.address < m.addressIdentifiers.size && mh.name < m.identifiers.size && d.name < m.identifiers.size then
        some (hexAddr m.addressIdentifiers[mh.address]! ++ "::" ++ m.identifierStr mh.name ++ "::" ++ m.identifierStr d.name)
      else none
    else none
  else none

mutual
/-- The body of the token subtree at `i` (preorder), and the index after it; `fuel` bounds the
recursion (every call spends one). -/
def body (m : CompiledModule) (t : SignatureToken) (out : ByteArray) (i fuel : Nat) : Option (ByteArray × Nat) :=
  if fuel = 0 then none
  else if i < t.size then
    let n := t[i]!
    let g := n.tag
    if bodyTag g != 0 then some (w8 out (bodyTag g), i + 1)
    else if g == TokenTag.vector then body m t (w8 out 9) (i + 1) (fuel - 1)
    else if g == TokenTag.typeParameter then some (w32 (w8 out 11) n.idx, i + 1)
    else if g == TokenTag.datatype then
      match datatypeName m n.idx with
      | none => none
      | some nm => some (w32 (wStr (w8 out 10) nm) 0, i + 1)
    else if g == TokenTag.datatypeInstantiation then
      match datatypeName m n.idx with
      | none => none
      | some nm => bodyArgs m t (w32 (wStr (w8 out 10) nm) n.arity) (i + 1) n.arity (fuel - 1)
    else
      -- signer, or a reference inside another type: no body form (the SDK's `unknown`)
      some (w8 out 12, i + subtreeLenAt t i)
  else none

/-- `k` sibling subtrees from `i`. -/
def bodyArgs (m : CompiledModule) (t : SignatureToken) (out : ByteArray) (i k fuel : Nat) : Option (ByteArray × Nat) :=
  if fuel = 0 then none
  else if k = 0 then some (out, i)
  else
    match body m t out i (fuel - 1) with
    | none => none
    | some (o, j) => bodyArgs m t o j (k - 1) (fuel - 1)
end

/-- One `OpenSignature`: `u8 reference (0 none, 1 immutable, 2 mutable) ++ body`. -/
def openSig (m : CompiledModule) (t : SignatureToken) (out : ByteArray) : Option ByteArray :=
  if t.size = 0 then none
  else
    let g := t[0]!.tag
    let (r, start) := if g == TokenTag.reference then (1, 1) else if g == TokenTag.mutableReference then (2, 1) else (0, 0)
    match body m t (w8 out r) start (4 * t.size + 4) with
    | none => none
    | some (o, j) => if j == t.size then some o else none

def sigList (m : CompiledModule) (sigIdx : Nat) (out : ByteArray) : Option ByteArray := Id.run do
  if sigIdx ≥ m.signatures.size then return none
  let s := m.signatures[sigIdx]!
  let mut o := w32 out s.size
  for t in s do
    match openSig m t o with
    | none => return none
    | some o2 => o := o2
  return some o

/-- Function `name` defined in `m` (status 0 and the signature), or status 2 (no such function). -/
def functionSig (m : CompiledModule) (name : ByteArray) (out : ByteArray) : Option ByteArray := Id.run do
  for d in m.functionDefs do
    if d.function < m.functionHandles.size then
      let h := m.functionHandles[d.function]!
      if h.module == m.selfModuleHandleIdx && h.name < m.identifiers.size && sameBytes m.identifiers[h.name]! name then
        let vis := if d.visibility == Visibility.publicVis then 1 else if d.visibility == Visibility.friendVis then 2 else 0
        let mut o := wBool (w8 (w8 out 0) vis) d.isEntry
        o := w32 o h.typeParameters.size
        for a in h.typeParameters do
          o := w8 o a
        match sigList m h.parameters o with
        | none => return none
        | some o2 =>
          match sigList m h.return_ o2 with
          | none => return none
          | some o3 => return some o3
  return some (w8 out 2)

/-- `Obj package ++ u32 n ++ n × (str module ++ str function)` →
`head ++ u32 n ++ n × (u8 status ++ signature)`, status 0 found, 1 no such module, 2 no such
function in it (see `docs/FACTS.md`). -/
def opMoveFunctions (inp : ByteArray) : Res := Id.run do
  match readObj inp 0 with
  | ObjR.bad m => return refuseRes m
  | ObjR.ok o j =>
    if !o.isPackage then return refuseRes (hexAddr o.id ++ " is not a package")
    if o.contents.size < 40 || !Fast.sameAt o.contents 0 o.id 0 32 then
      return refuseRes (hexAddr o.id ++ ": the package names another id")
    match moduleMap o.contents with
    | none => return refuseRes (hexAddr o.id ++ ": module map unreadable")
    | some mods =>
      if j + 4 > inp.size then return badRes "truncated request"
      let n := u32le inp j
      let mut i := j + 4
      let mut out := w32 (wObjHead ByteArray.empty o) n
      -- each module is deserialized once per call
      let mut cache : Array (ByteArray × CompiledModule) := #[]
      for _ in [0:n] do
        match readLen32 inp i with
        | none => return badRes "truncated module name"
        | some (mname, i1) =>
          match readLen32 inp i1 with
          | none => return badRes "truncated function name"
          | some (fname, i2) =>
            i := i2
            let mut cm : Option CompiledModule := none
            for p in cache do
              if sameBytes p.1 mname then cm := some p.2
            if cm.isNone then
              match findModule mods mname with
              | none => cm := none
              | some bytes =>
                match deserialize bytes BinaryConfig.default with
                | DeserializeResult.err e =>
                  return refuseRes ("module " ++ asText mname ++ " of " ++ hexAddr o.id ++
                    " does not deserialize: " ++ StatusCode.name e.major)
                | DeserializeResult.ok m =>
                  if !sameBytes m.selfNameBytes mname then
                    return refuseRes ("module map entry " ++ asText mname ++ " holds module " ++ m.selfName)
                  cache := cache.push (mname, m)
                  cm := some m
            match cm with
            | none => out := w8 out 1
            | some m =>
              match functionSig m fname out with
              | none => return refuseRes ("function " ++ asText mname ++ "::" ++ asText fname ++
                  ": its signature has an index out of range")
              | some o2 => out := o2
      if i != inp.size then return badRes "bytes after the request"
      return okRes out

end Facts.Pkg
