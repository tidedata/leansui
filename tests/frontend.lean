/-! Front-end cases where leanc must follow Lean's own rules: `default` as `deriving Inhabited`
makes it (structure field defaults, the first constructor that has a default), `x.f` putting `x`
at the first parameter of its type, a `|` left of an inner `match`'s arms belonging to the outer
one, branches whose type only the other branch gives (`#[]`, `none`, `.ctor`, `⟨⟩`, `default`),
`;` between statements on one line, and `#[]` or `none` whose type a later use decides. -/

structure P where
  a : Nat := 7
  b : String := "x"
  c : Bool := true
  deriving Inhabited

inductive Color where
  | red | green
  deriving Inhabited

inductive T where
  | leaf (s : String) (n : UInt32)
  | node (l : Array T)
  deriving Inhabited

inductive L where
  | cons (h : Nat) (t : L)
  | nil
  deriving Inhabited

inductive M where
  | pair (a : Nat × L) (s : String)
  | other
  deriving Inhabited

structure Q where
  p : P
  o : Option Nat
  t : T
  pr : Nat × String
  ch : Char
  bs : ByteArray
  col : Color
  l : L
  m : M
  k : UInt64 := 42
  deriving Inhabited

structure Pt where
  x : Nat
  y : Nat
  deriving Inhabited

inductive Sh where
  | circle (r : Nat)
  | sq (s : Nat)
  deriving Inhabited

def showT (t : T) : String :=
  match t with
  | .leaf s n => s!"leaf {s.length} {n}"
  | .node l => s!"node {l.size}"

def lenL (l : L) : Nat := Id.run do
  let mut n := 0
  let mut c := l
  for _ in [0:100] do
    match c with
    | .cons _ t => n := n + 1; c := t
    | .nil => break
  return n

def area (s : Sh) : Nat :=
  match s with
  | .circle r => 3 * r * r
  | .sq s => s * s

/-- `q.score 1`: `q` is the second argument. -/
def Q.score (k : Nat) (q : Q) : Nat := q.k.toNat + k

def pick (o : Option Nat) (p : Option Nat) : Nat :=
  match o with
  | some a =>
    match p with
    | some b => a + b
    | none => a
  | none => 0

def arms (o : Option Nat) : Nat := Id.run do
  let xs := match o with
    | none => #[]
    | some n => #[n, n + 1]
  let y := match o with
    | some _ => none
    | none => some 5
  let z := match xs.size with
    | 0 => 7
    | n => n * 10
  return xs.size + (match y with | some v => v | none => 100) + z

def branches (k : Nat) : String :=
  let a := if k > 3 then none else some k
  let b := if k > 9 then .sq 2 else Sh.circle k
  let c := if k > 9 then ⟨1, 2⟩ else ({ x := 7, y := 8 } : Pt)
  let d := if k > 9 then { x := 0, y := 0 } else Pt.mk k k
  let e := if k > 9 then default else Pt.mk 3 4
  let f := if k > 3 then (1 + 2) * 3 else k
  let g := if k > 3 then #[] else #[k]
  s!"{a.isSome} {area b} {c.x} {d.y} {e.x} {f} {g.size}"

def semis (n : Nat) : Nat := Id.run do
  let mut a := 0; let mut b := 1
  for i in [0:n] do
    a := a + i; b := b * 2
    if a > 100 then break
  return a + b

def holes (n : Nat) : Bool × Array ByteArray := Id.run do
  let bad := (false, #[])
  if n < 3 then
    return bad
  let mut out := #[]
  for i in [0:n] do
    out := out.push ((ByteArray.empty).push i.toUInt8)
  return (true, out)

def lastThree (n : Nat) : Option String := Id.run do
  let mut r := none
  for i in [0:n] do
    if i % 3 == 0 then r := some s!"at {i}"
  return r

def evens (xs : Array Nat) : Nat := Id.run do
  let mut acc := #[]
  for x in xs do
    if x % 2 == 0 then acc := acc.push x
  let mut s := 0
  for y in acc do
    s := s + y
  return s + acc.size

def main : IO Unit := do
  let q : Q := default
  IO.println s!"{q.p.a} {q.p.b} {q.p.c} {q.o.isSome} {showT q.t} {q.pr.1} {q.pr.2.length} {q.ch.toNat} {q.bs.size}"
  match q.col with
  | .red => IO.println "red"
  | .green => IO.println "green"
  IO.println s!"{lenL q.l} {q.k}"
  match q.m with
  | .pair (a, l) s => IO.println s!"pair {a} {lenL l} {s.length}"
  | .other => IO.println "other"
  let s : Sh := default
  let pt : Pt := default
  IO.println s!"{area s} {pt.x} {pt.y} {q.score 1}"
  IO.println s!"{pick (some 1) none} {pick none (some 2)} {pick (some 3) (some 4)}"
  IO.println s!"{arms none} {arms (some 3)}"
  IO.println (branches 5); IO.println (branches 2)
  IO.println s!"{semis 5} {semis 50}"
  IO.println s!"{(holes 1).2.size} {(holes 5).1} {(holes 5).2.size} {(holes 5).2[4]!.size}"
  IO.println s!"{(lastThree 0).isSome} {match lastThree 8 with | some s => s | none => "-"}"
  IO.println s!"{evens #[1, 2, 3, 4, 10]}"
