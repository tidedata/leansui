import Encoding.Bcs

/-!
# One strict BCS reader for every Move struct WalrusOS reads

A Move struct's BCS layout is written down once as a `Ty` (a schema), and `dec` reads any schema.
Because there is one reader, there is one proof (`Sui/FactsBcsProof.lean`): for every schema `t`,

    decodeFull t b = some v  ↔  WT t v ∧ b.data.toList = enc t v

where `enc` is BCS written as plain list functions and `WT t v` says `v` is a value of `t`. So a
schema's reader accepts exactly the canonical encodings of its values and nothing else: no
trailing bytes, no non-shortest ULEB128 lengths, no bool or option tag other than 0 and 1, no
length above 2^31 − 1, no ill-formed UTF-8 in a `str`. The schemas themselves (one line per Move
field) are in `Sui/FactsObj.lean`.

Values (`V`) are untyped trees: integers up to `u64` are `num` (leanc's `Nat` is one 64-bit
word), `u128` / `u256` / addresses are their bytes (little-endian for the integers), vectors are
`cons` lists, structs are right-nested `pair`s ending in `unit`.

leanc compiles this file: everything is first-order and monomorphic, and every recursion is on a
counter that `if n = 0` tests, so the official toolchain finds the termination measures itself.
-/

namespace Facts

/-- A BCS layout. -/
inductive Ty where
  | u8
  | u16
  | u32
  | u64
  /-- 16 bytes, little-endian. -/
  | u128
  /-- 32 bytes, little-endian. -/
  | u256
  /-- `bool`: one byte, 0 or 1. -/
  | bool
  /-- `address`, `ID`, `UID`: 32 bytes. -/
  | addr
  /-- `vector<u8>`. -/
  | bytes
  /-- `std::string::String` (and `ascii::String`): `vector<u8>` that is valid UTF-8. -/
  | str
  | vec (t : Ty)
  | opt (t : Ty)
  | pair (a b : Ty)
  | unit
  deriving Inhabited

/-- A decoded value. -/
inductive V where
  | num (n : Nat)
  | bool (b : Bool)
  | bytes (b : ByteArray)
  | nil
  | cons (h t : V)
  | nothing
  | just (v : V)
  | pair (a b : V)
  | unit
  deriving Inhabited

/-- BCS's longest sequence (`bcs` crate `MAX_SEQUENCE_LENGTH`). -/
def maxLen : Nat := 2147483647

/-- `k` bytes from `i`, little-endian (the caller has checked `i + k ≤ b.size`). -/
def leNat (b : ByteArray) (i k : Nat) : Nat :=
  if k = 0 then 0 else b[i]!.toNat + 256 * leNat b (i + 1) (k - 1)

/-- ULEB128 with at most `fuel` bytes, refusing a zero last digit after the first byte (a
non-shortest form). -/
def ulebGo (b : ByteArray) (i fuel : Nat) : Option (Nat × Nat) :=
  if fuel = 0 then none
  else if i < b.size then
    let x := b[i]!.toNat
    if x < 128 then some (x, i + 1)
    else
      match ulebGo b (i + 1) (fuel - 1) with
      | none => none
      | some (r, j) => if r = 0 then none else some (x - 128 + 128 * r, j)
  else none

/-- A BCS length or variant index: shortest-form ULEB128 of a `u32` (at most 5 bytes). -/
def uleb32 (b : ByteArray) (i : Nat) : Option (Nat × Nat) :=
  match ulebGo b i 5 with
  | none => none
  | some (n, j) => if n < 4294967296 then some (n, j) else none

def fixedNum (b : ByteArray) (i k : Nat) : Option (V × Nat) :=
  if i + k ≤ b.size then some (V.num (leNat b i k), i + k) else none

def fixedBytes (b : ByteArray) (i k : Nat) : Option (V × Nat) :=
  if i + k ≤ b.size then some (V.bytes (b.extract i (i + k)), i + k) else none

def flag (b : ByteArray) (i : Nat) : Option (Bool × Nat) :=
  if i < b.size then
    let x := b[i]!.toNat
    if x = 0 then some (false, i + 1)
    else if x = 1 then some (true, i + 1)
    else none
  else none

def utf8Ok (v : ByteArray) : Bool := Bcs.utf8Valid v 0 v.size

def byteVec (b : ByteArray) (i : Nat) (text : Bool) : Option (V × Nat) :=
  match uleb32 b i with
  | none => none
  | some (n, j) =>
    if n ≤ maxLen && j + n ≤ b.size then
      let v := b.extract j (j + n)
      if text && !utf8Ok v then none else some (V.bytes v, j + n)
    else none

mutual
/-- One value of layout `t` at `i`: the value and the position after it. -/
def dec (t : Ty) (b : ByteArray) (i : Nat) : Option (V × Nat) :=
  match t with
  | Ty.u8 => fixedNum b i 1
  | Ty.u16 => fixedNum b i 2
  | Ty.u32 => fixedNum b i 4
  | Ty.u64 => fixedNum b i 8
  | Ty.u128 => fixedBytes b i 16
  | Ty.u256 => fixedBytes b i 32
  | Ty.addr => fixedBytes b i 32
  | Ty.bool =>
    match flag b i with
    | none => none
    | some (x, j) => some (V.bool x, j)
  | Ty.bytes => byteVec b i false
  | Ty.str => byteVec b i true
  | Ty.vec u =>
    match uleb32 b i with
    | none => none
    | some (n, j) => if n ≤ maxLen then decN u n b j else none
  | Ty.opt u =>
    match flag b i with
    | none => none
    | some (x, j) =>
      if x then
        match dec u b j with
        | none => none
        | some (v, k) => some (V.just v, k)
      else some (V.nothing, j)
  | Ty.pair x y =>
    match dec x b i with
    | none => none
    | some (a, j) =>
      match dec y b j with
      | none => none
      | some (c, k) => some (V.pair a c, k)
  | Ty.unit => some (V.unit, i)

/-- `n` values of layout `t` in a row, as a `cons` list. -/
def decN (t : Ty) (n : Nat) (b : ByteArray) (i : Nat) : Option (V × Nat) :=
  if n = 0 then some (V.nil, i)
  else
    match dec t b i with
    | none => none
    | some (x, j) =>
      match decN t (n - 1) b j with
      | none => none
      | some (xs, k) => some (V.cons x xs, k)
end

/-- A whole buffer as one value of layout `t`: refused unless the value ends exactly at the end. -/
def decodeFull (t : Ty) (b : ByteArray) : Option V :=
  match dec t b 0 with
  | none => none
  | some (v, j) => if j = b.size then some v else none

-- ------------------------------------------------------------------ schema helpers

/-- `Option<T>` etc. are `Ty` constructors; a struct is its fields, right-nested. -/
def s2 (a b : Ty) : Ty := Ty.pair a (Ty.pair b Ty.unit)
def s3 (a b c : Ty) : Ty := Ty.pair a (s2 b c)
def s4 (a b c d : Ty) : Ty := Ty.pair a (s3 b c d)
def s5 (a b c d e : Ty) : Ty := Ty.pair a (s4 b c d e)
def s6 (a b c d e f : Ty) : Ty := Ty.pair a (s5 b c d e f)
def s7 (a b c d e f g : Ty) : Ty := Ty.pair a (s6 b c d e f g)
def s8 (a b c d e f g h : Ty) : Ty := Ty.pair a (s7 b c d e f g h)
def s9 (a b c d e f g h i : Ty) : Ty := Ty.pair a (s8 b c d e f g h i)
def s10 (a b c d e f g h i j : Ty) : Ty := Ty.pair a (s9 b c d e f g h i j)

-- ------------------------------------------------------------------ reading values

/-- Field `k` of a struct value (right-nested pairs). -/
def field (v : V) (k : Nat) : V :=
  match v with
  | V.pair a rest => if k = 0 then a else field rest (k - 1)
  | _ => V.unit

def V.asNat (v : V) : Nat :=
  match v with
  | V.num n => n
  | _ => 0

def V.asBool (v : V) : Bool :=
  match v with
  | V.bool x => x
  | _ => false

def V.asBytes (v : V) : ByteArray :=
  match v with
  | V.bytes x => x
  | _ => ByteArray.empty

/-- A `cons` list's length. -/
def V.count (v : V) : Nat :=
  match v with
  | V.cons _ t => 1 + V.count t
  | _ => 0

/-- Element `k` of a `cons` list. -/
def V.at (v : V) (k : Nat) : V :=
  match v with
  | V.cons h t => if k = 0 then h else V.at t (k - 1)
  | _ => V.unit

/-- `num` from `u64` / `u32` / ... fields; for `u128` bytes, the low and high 64-bit halves. -/
def lo64 (x : ByteArray) : Nat := if x.size < 8 then 0 else leNat x 0 8
def hi64 (x : ByteArray) : Nat := if x.size < 16 then 0 else leNat x 8 8

end Facts
