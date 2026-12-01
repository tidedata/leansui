/-!
# Hash tables

Open-addressing tables over flat arrays. They are plain immutable Lean
values; every operation takes the table and returns the new one. Because
the callers hold the only reference, destructuring the old table hands its
arrays over and `set!`/`push` update them in place: functional code, no
copying.
-/

/-- A set of non-zero 64-bit keys. -/
structure Set64 where
  slots : Array UInt64
  count : Nat

namespace Set64

/-- An empty set with `cap` slots (a power of two). -/
def create (cap : Nat) : Set64 := ⟨Array.replicate cap 0, 0⟩

def contains (s : Set64) (k : UInt64) : Bool := Id.run do
  let mask := s.slots.size - 1
  let mut i := k.toNat &&& mask
  for _ in [0:s.slots.size] do
    let e := s.slots[i]!
    if e == k then
      return true
    if e == 0 then
      return false
    i := (i + 1) &&& mask
  return false

/-- Adds `k`. The caller keeps the set at most half full. -/
def insert (s : Set64) (k : UInt64) : Set64 := Id.run do
  let ⟨slots, count⟩ := s
  let mask := slots.size - 1
  let mut i := k.toNat &&& mask
  for _ in [0:slots.size] do
    let e := slots[i]!
    if e == k then
      return ⟨slots, count⟩
    if e == 0 then
      return ⟨slots.set! i k, count + 1⟩
    i := (i + 1) &&& mask
  return ⟨slots, count⟩

end Set64
