/-!
# Shared Proof Utilities for `lean-sui-client` Formal Verification

Pure Lean 4 kernel-checked helper lemmas shared across all verification suites.
No `sorry`, no custom `axiom`, no `native_decide`.
-/

namespace Proofs

/-- Two `ByteArray`s are equal iff their underlying `Array UInt8` data are equal. -/
theorem byteArray_ext {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

/-- `ByteArray.size` equals the underlying array's size. -/
theorem byteArray_size_eq (b : ByteArray) : b.size = b.data.size := rfl

/-- `ByteArray.empty` has size 0. -/
theorem byteArray_empty_size : ByteArray.empty.size = 0 := rfl

/-- `ByteArray.push` increments size by 1. -/
theorem byteArray_push_size (b : ByteArray) (x : UInt8) :
    (b.push x).size = b.size + 1 :=
  ByteArray.size_push

/-- `ByteArray.append` adds sizes. -/
theorem byteArray_append_size (a b : ByteArray) :
    (a ++ b).size = a.size + b.size :=
  ByteArray.size_append

end Proofs
