import Sui.FactsObj
import Sui.Types
import Sui.Digest
import Sui.FactsMath

/-!
# Ops 29–31: transaction effects, transaction bodies and owners, as WalrusOS acts on them

* **Op 29, effects.** After every transaction WalrusOS waits until leanverify has proven its
  effects (certified checkpoint, effects digest in the contents). What it then does with them is
  decided here: did it succeed (and the failure, with Move's abort code), the gas it cost
  (computation + storage − rebate, which may be negative), every object it changed (input and
  output state, version, digest, owner, created / deleted), the objects it created, and the one
  object the proof of these effects is anchored on (`anchor`: the gas coin, else the first object
  created, else the first written; `Sui/FactsEffectsProof.lean`). The effects must be one strict
  `TransactionEffects` value (`Sui.effects`, the validator the light verifier uses), or, if it
  is of a layout this reader does not know, only its status is read (as the SDK does).
* **Op 30, transaction bodies.** Mode 0: the wallet reported `digest` for a transaction the OS
  built; the signed body must hash to `digest` and carry the same sender and the same
  programmable transaction (`TransactionKind` bytes) as the OS's; a wallet may re-pick gas,
  nothing else. Mode 1: the OS's own built body: its digest, sender, gas data, and whether the
  gas price is the verified reference price and the budget within the cap.
* **Op 31, owners.** A Sui `Owner` (BCS, as op 7 returns it) as kind, address and version.

Encodings: `docs/FACTS.md`.
-/

namespace Facts.Eff

open Facts Bcs

-- ------------------------------------------------------------------ owners

/-- An `Owner` at `p` (validated by `Sui.owner`): kind 0 address, 1 object, 2 shared, 3 immutable,
4 consensus address, 5 party; the address (kinds 0, 1, 4) and version (2, 4, 5); the end. -/
structure Own where
  kind : Nat
  addr : ByteArray
  version : Nat
  deriving Inhabited

def ownerAt (b : ByteArray) (p : Nat) : Option (Own × Nat) :=
  let c := Sui.owner b (start p)
  if c.err != 0 then none
  else
    let k := u8At b p
    if k == 0 || k == 1 then some (⟨k, b.extract (p + 1) (p + 33), 0⟩, c.pos)
    else if k == 2 then some (⟨2, ByteArray.empty, (u64At b (p + 1)).toNat⟩, c.pos)
    else if k == 3 then some (⟨3, ByteArray.empty, 0⟩, c.pos)
    else if k == 4 then some (⟨4, b.extract (p + 9) (p + 41), (u64At b (p + 1)).toNat⟩, c.pos)
    else some (⟨5, ByteArray.empty, (u64At b (p + 1)).toNat⟩, c.pos)

/-- 32 bytes, or 32 zero bytes when `x` is not 32 bytes long. -/
def wZ (out x : ByteArray) : ByteArray := if x.size == 32 then out ++ x else Fast.pushZeros out 32

def noOwner : Own := ⟨255, ByteArray.empty, 0⟩

/-- `u8 kind ++ address(32, zero if none) ++ u64 version` (41 bytes). -/
def wOwn (out : ByteArray) (o : Own) : ByteArray := w64 (wZ (w8 out o.kind) o.addr) o.version

-- ------------------------------------------------------------------ the anchor and the gas

/-- One changed object as the choices need it: output state (0 does not exist, 1 object write,
2 package write, 3 accumulator write) and id operation (0 none, 1 created, 2 deleted). -/
structure Chg where
  outState : Nat
  idOp : Nat
  deriving Inhabited

def Chg.written (c : Chg) : Bool := c.outState == 1 || c.outState == 2

def isCreatedWrite (c : Chg) : Bool := c.idOp == 1 && c.outState == 1
def isObjectWrite (c : Chg) : Bool := c.outState == 1

/-- The tests the anchor tries, in order: 0 created object write, 1 object write, 2 any write. -/
def sel (k : Nat) (c : Chg) : Bool :=
  if k = 0 then isCreatedWrite c else if k = 1 then isObjectWrite c else c.written

/-- The first index `≥ i` whose change passes test `k`. -/
def firstFrom (cs : Array Chg) (k i n : Nat) : Option Nat :=
  if n = 0 then none
  else if i < cs.size then
    if sel k cs[i]! then some i else firstFrom cs k (i + 1) (n - 1)
  else none

def first (cs : Array Chg) (k : Nat) : Option Nat := firstFrom cs k 0 cs.size

/-- The gas coin's index, when the gas coin was written. -/
def gasPick (cs : Array Chg) (gas : Option Nat) : Option Nat :=
  match gas with
  | some i => if i < cs.size && cs[i]!.written then some i else none
  | none => none

/-- The object the proof of the effects is anchored on (any written object proves them): the
gas coin when it was written, else the first object created, else the first object written,
else the first package written. -/
def anchor (cs : Array Chg) (gas : Option Nat) : Option Nat :=
  match gasPick cs gas with
  | some i => some i
  | none =>
    match first cs 0 with
    | some i => some i
    | none =>
      match first cs 1 with
      | some i => some i
      | none => first cs 2

/-- `computation + storage − rebate` as (negative?, magnitude), or `none` past `u64`. -/
def netGas (c s r : Nat) : Option (Bool × Nat) :=
  if r ≤ c then
    if c - r ≤ U64.MAX - s then some (false, c - r + s) else none
  else if r - c ≤ s then some (false, s - (r - c))
  else some (true, r - c - s)

-- ------------------------------------------------------------------ the failure

def errorNames : Array String := #["InsufficientGas", "InvalidGasObject", "InvariantViolation",
  "FeatureNotYetSupported", "MoveObjectTooBig", "MovePackageTooBig", "CircularObjectOwnership",
  "InsufficientCoinBalance", "CoinBalanceOverflow", "PublishErrorNonZeroAddress",
  "SuiMoveVerificationError", "MovePrimitiveRuntimeError", "MoveAbort",
  "VMVerificationOrDeserializationError", "VMInvariantViolation", "FunctionNotFound", "ArityMismatch",
  "TypeArityMismatch", "NonEntryFunctionInvoked", "CommandArgumentError", "TypeArgumentError",
  "UnusedValueWithoutDrop", "InvalidPublicFunctionReturnType", "InvalidTransferObject",
  "EffectsTooLarge", "PublishUpgradeMissingDependency", "PublishUpgradeDependencyDowngrade",
  "PackageUpgradeError", "WrittenObjectsTooLarge", "CertificateDenied", "SuiMoveVerificationTimedout",
  "SharedObjectOperationNotAllowed", "InputObjectDeleted", "ExecutionCancelledDueToSharedObjectCongestion",
  "AddressDeniedForCoin", "CoinTypeGlobalPause", "ExecutionCancelledDueToRandomnessUnavailable",
  "MoveVectorElemTooBig", "MoveRawValueTooBig", "InvalidLinkage", "InsufficientFundsForWithdraw",
  "NonExclusiveWriteInputObjectModified"]

/-- English ordinal (`1st`, `2nd`, `3rd`, `11th`, `22nd`, ...). -/
def ordinal (n : Nat) : String :=
  let t := n % 100
  let suf := if t ≥ 11 && t ≤ 13 then "th" else if n % 10 == 1 then "st" else if n % 10 == 2 then "nd"
    else if n % 10 == 3 then "rd" else "th"
  toString n ++ suf

structure Failure where
  /-- The `ExecutionFailureStatus` variant, or 2^32 − 1 when the status is success. -/
  variant : Nat
  command : Option Nat
  message : String
  deriving Inhabited

/-- `ExecutionStatus` at `p` (validated): `none` for success. Messages as the SDK words them
(`MoveAbort in 2nd command, abort code: 12, in '0x…::vault::draw' (instruction 31)`). -/
def failureAt (b : ByteArray) (p : Nat) : Option Failure := Id.run do
  if u8At b p == 0 then return none
  let v := Bcs.uleb32 b (start (p + 1))
  let variant := v.val
  let name := if variant < errorNames.size then errorNames[variant]! else "Unknown error"
  let endC := Sui.executionStatus b (start p)
  if endC.err != 0 then
    -- a variant this reader does not know: the SDK's "ExecutionFailed"
    return some ⟨variant, none, "ExecutionFailed"⟩
  -- the command index: the Option<u64> after the error
  let ek := Sui.errorKind b (start (p + 1))
  let cmd := if u8At b ek.pos == 1 then some (u64At b (ek.pos + 1)).toNat else none
  if variant != 12 then return some ⟨variant, cmd, name⟩
  -- MoveAbort(MoveLocation { module: { address, name }, function, instruction, function_name }, code)
  let q := v.cur.pos
  let addr := b.extract q (q + 32)
  let ml := length b (start (q + 32))
  let mname := String.fromUTF8! (b.extract ml.cur.pos (ml.cur.pos + ml.val))
  let r := ml.cur.pos + ml.val
  let instr := u16At b (r + 2)
  let mut s := r + 4
  let mut fname := ""
  if u8At b s == 1 then
    let fl := length b (start (s + 1))
    fname := String.fromUTF8! (b.extract fl.cur.pos (fl.cur.pos + fl.val))
    s := fl.cur.pos + fl.val
  else s := s + 1
  let code := (u64At b s).toNat
  let head := match cmd with
    | some k => "MoveAbort in " ++ ordinal (k + 1) ++ " command"
    | none => "MoveAbort"
  let loc := hexAddr addr ++ "::" ++ mname ++ (if fname == "" then "" else "::" ++ fname)
  return some ⟨12, cmd, head ++ ", abort code: " ++ toString code ++ ", in '" ++ loc ++ "' (instruction " ++
    toString instr ++ ")"⟩

-- ------------------------------------------------------------------ op 29

/-- A digest newtype (`0x20 ++ 32 bytes`) at `p`. -/
def dig (b : ByteArray) (p : Nat) : ByteArray := b.extract (p + 1) (p + 33)

def none32 : Nat := 4294967295

def wOptIdx (out : ByteArray) (x : Option Nat) : ByteArray :=
  match x with
  | some i => w32 out i
  | none => w32 out none32

/-- The changed objects of strict V2 effects from `p` (the `changed_objects` length): records
(see `docs/FACTS.md`) and the choices' view of them. -/
def changesV2 (b : ByteArray) (p lamport : Nat) : Option (ByteArray × Array Chg) := Id.run do
  let n := length b (start p)
  let mut c := n.cur.pos
  let mut out := w32 ByteArray.empty n.val
  let mut cs : Array Chg := #[]
  for _ in [0:n.val] do
    let id := b.extract c (c + 32)
    c := c + 32
    -- ObjectIn: NotExist | Exist((version, digest), owner)
    let inTag := u8At b c
    let mut inVer := 0
    let mut inDig := ByteArray.empty
    let mut inOwn := noOwner
    if inTag == 1 then
      inVer := (u64At b (c + 1)).toNat
      inDig := dig b (c + 9)
      match ownerAt b (c + 42) with
      | none => return none
      | some (o, e) =>
        inOwn := o
        c := e
    else c := c + 1
    -- ObjectOut: NotExist | ObjectWrite(digest, owner) | PackageWrite((version, digest)) | AccumulatorWriteV1
    let outTag := u8At b c
    let mut outVer := 0
    let mut outDig := ByteArray.empty
    let mut outOwn := noOwner
    if outTag == 1 then
      outVer := lamport
      outDig := dig b (c + 1)
      match ownerAt b (c + 34) with
      | none => return none
      | some (o, e) =>
        outOwn := o
        c := e
    else if outTag == 2 then
      outVer := (u64At b (c + 1)).toNat
      outDig := dig b (c + 9)
      c := c + 42
    else if outTag == 3 then
      let e := Sui.objectOut b (start c)
      if e.err != 0 then return none
      c := e.pos
    else c := c + 1
    let idOp := u8At b c
    c := c + 1
    out := out ++ id
    out := wBool out (inTag == 1)
    out := w64 out inVer
    out := wZ out inDig
    out := wOwn out inOwn
    out := w8 out (if outTag ≤ 3 then outTag else 0)
    out := w64 out outVer
    out := wZ out outDig
    out := wOwn out outOwn
    out := w8 out idOp
    cs := cs.push ⟨outTag, idOp⟩
  return some (out, cs)

/-- Op 29. `u8 form ++ u32 len ++ bytes`: form 0, effects BCS the caller had proven
(leanverify's checkpoint check); form 1, a `SUIOV001` object proof, verified here, whose effects
are read. Output in `docs/FACTS.md`. -/
def opEffects (inp : ByteArray) : Res := Id.run do
  if inp.size < 5 then return badRes "truncated request"
  let form := inp[0]!.toNat
  match readLen32 inp 1 with
  | none => return badRes "truncated effects"
  | some (payload, j) =>
    if j != inp.size then return badRes "bytes after the request"
    let mut b := payload
    let mut checkpoint := 0
    if form == 1 then
      match verifyBundle payload with
      | none => return refuseRes ("object proof refused: " ++ bundleRefusal payload)
      | some v =>
        checkpoint := v.checkpointSeq.toNat
        -- the effects are the bundle's fifth part
        let mut off := 9
        let mut parts : Array ByteArray := #[]
        for _ in [0:6] do
          match readLen32 payload off with
          | some (x, nxt) =>
            parts := parts.push x
            off := nxt
          | none => return refuseRes "object proof: truncated"
        b := parts[4]!
    else if form != 0 then return badRes "unknown form"
    if b.size < 2 then return refuseRes "effects too short"
    let ver := u8At b 0
    if ver > 1 then return refuseRes "not TransactionEffects"
    let full := Sui.effects b (start 0)
    let known := full.err == 0 && full.pos == b.size
    let stEnd := Sui.executionStatus b (start 1)
    let fail := failureAt b 1
    let mut out := w8 (w8 ByteArray.empty (ver + 1)) (if fail.isNone && u8At b 1 == 0 then 1 else 0)
    match fail with
    | none => out := wStr (w64 (w8 (w32 out none32) 0) 0) ""
    | some f =>
      out := w32 out f.variant
      out := match f.command with
        | some k => w64 (w8 out 1) k
        | none => w64 (w8 out 0) 0
      out := wStr out f.message
    out := w64 out checkpoint
    if !known then
      if u8At b 1 > 1 then return refuseRes "not TransactionEffects"
      -- layout unknown: the status alone (as the SDK's extractStatusFromEffectsBcs)
      return okRes (w8 out 0)
    let e0 := stEnd.pos
    let epoch := (u64At b e0).toNat
    let comp := (u64At b (e0 + 8)).toNat
    let stor := (u64At b (e0 + 16)).toNat
    let reb := (u64At b (e0 + 24)).toNat
    let nonref := (u64At b (e0 + 32)).toNat
    match netGas comp stor reb with
    | none => return refuseRes "gas past u64"
    | some (neg, mag) =>
      out := w8 out (ver + 1)
      out := w64 (w64 (w64 (w64 (w64 out epoch) comp) stor) reb) nonref
      out := w64 (wBool out neg) mag
      let p := e0 + 40
      if ver == 0 then
        -- V1: modified_at_versions, shared_objects, then the transaction digest
        let c := Sui.vecObjRef b (fixedVec b (start p) 40)
        -- the changed objects of V1 effects are not read here (WalrusOS's own transactions are V2)
        return okRes (out ++ dig b c.pos)
      out := out ++ dig b p
      -- gas_object_index: Option<u32>
      let gp := p + 33
      let gas := if u8At b gp == 1 then some (u32At b (gp + 1)) else none
      let c1 := start (if u8At b gp == 1 then gp + 5 else gp + 1)
      let c2 := Sui.vecDigestNt b (Sui.optDigestNt b c1)
      let lamport := (u64At b c2.pos).toNat
      match changesV2 b (c2.pos + 8) lamport with
      | none => return refuseRes "effects changes unreadable"
      | some (recs, cs) =>
        out := w64 out lamport
        out := out ++ recs
        let gasOk := match gas with
          | some i => if i < cs.size then some i else none
          | none => none
        out := wOptIdx out gasOk
        out := wOptIdx out (anchor cs gas)
        let mut created : Array Nat := #[]
        for k in [0:cs.size] do
          if isCreatedWrite cs[k]! then created := created.push k
        out := w32 out created.size
        for k in created do
          out := w32 out k
        return okRes out

-- ------------------------------------------------------------------ op 30

/-- A strict `TransactionData` (V1): `(kind span, sender, gas owner, price, budget, payments)`. -/
structure TxBody where
  kindStart : Nat
  kindEnd : Nat
  sender : ByteArray
  gasOwner : ByteArray
  price : Nat
  budget : Nat
  payments : Nat
  deriving Inhabited

def txBody (b : ByteArray) : Option TxBody :=
  let full := Sui.transactionData b (start 0)
  if full.err != 0 || full.pos != b.size || u8At b 0 != 0 then none
  else
    let k := Sui.transactionKind b (enter (enter (start 1)))
    if k.err != 0 then none
    else
      let s := k.pos
      let np := length b (start (s + 32))
      let pe := np.cur.pos + 73 * np.val
      some ⟨1, s, b.extract s (s + 32), b.extract pe (pe + 32), (u64At b (pe + 32)).toNat, (u64At b (pe + 40)).toNat, np.val⟩

def wBody (out : ByteArray) (t : TxBody) : ByteArray :=
  w32 (w64 (w64 (out ++ t.sender ++ t.gasOwner) t.price) t.budget) t.payments

/-- Op 30. Mode 0: `u8 0 ++ digest(32) ++ u32 len ++ signed body ++ u32 len ++ built body` →
`u8 same ++ str reason ++ signed body facts`; refused when the signed body does not hash to the
digest. Mode 1: `u8 1 ++ u64 reference gas price ++ u64 max budget ++ u32 len ++ built body` →
`digest(32) ++ body facts ++ u8 price is the reference ++ u8 budget ≤ max ++ u8 sender is not 0x0`. -/
def opTxBody (inp : ByteArray) : Res := Id.run do
  if inp.size < 1 then return badRes "truncated request"
  let mode := inp[0]!.toNat
  if mode == 0 then
    if inp.size < 33 then return badRes "truncated request"
    let want := inp.extract 1 33
    match readLen32 inp 33 with
    | none => return badRes "truncated signed body"
    | some (signed, i) =>
      match readLen32 inp i with
      | none => return badRes "truncated built body"
      | some (built, j) =>
        if j != inp.size then return badRes "bytes after the request"
        if !sameBytes (Sui.transactionDigest signed ⟨0, signed.size⟩) want then
          return refuseRes "the signed body does not hash to the digest"
        match txBody signed with
        | none => return refuseRes "the signed body is not a TransactionData V1"
        | some s =>
          match txBody built with
          | none => return badRes "the built body is not a TransactionData V1"
          | some o =>
            let sameKind := (s.kindEnd - s.kindStart) == (o.kindEnd - o.kindStart) &&
              Fast.sameAt signed s.kindStart built o.kindStart (s.kindEnd - s.kindStart)
            let sameSender := sameBytes s.sender o.sender
            let reason := if !sameSender then "the wallet signed for another sender"
              else if !sameKind then "the wallet signed a different transaction than the one prepared" else ""
            return okRes (wBody (wStr (wBool ByteArray.empty (sameKind && sameSender)) reason) s)
  else if mode == 1 then
    if inp.size < 17 then return badRes "truncated request"
    let ref := u64le inp 1
    let maxB := u64le inp 9
    match readLen32 inp 17 with
    | none => return badRes "truncated built body"
    | some (built, j) =>
      if j != inp.size then return badRes "bytes after the request"
      match txBody built with
      | none => return badRes "the built body is not a TransactionData V1"
      | some o =>
        let zero := Fast.pushZeros ByteArray.empty 32
        let out := wBody (ByteArray.empty ++ Sui.transactionDigest built ⟨0, built.size⟩) o
        return okRes (wBool (wBool (wBool out (o.price == ref)) (o.budget ≤ maxB)) (!sameBytes o.sender zero))
  else return badRes "unknown mode"

-- ------------------------------------------------------------------ op 31

/-- Op 31. `u32 len ++ Owner BCS` → `u8 kind ++ address(32) ++ u64 version` (`wOwn`); the owner
must be one strict `Owner` value, all of the bytes. -/
def opOwner (inp : ByteArray) : Res :=
  match readLen32 inp 0 with
  | none => badRes "truncated owner"
  | some (ob, j) =>
    if j != inp.size then badRes "bytes after the owner"
    else
      match ownerAt ob 0 with
      | none => refuseRes "not a Sui Owner"
      | some (o, e) => if e != ob.size then refuseRes "bytes after the Owner" else okRes (wOwn ByteArray.empty o)

end Facts.Eff
