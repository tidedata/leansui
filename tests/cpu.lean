import Fast
import Cpu

/-! `leansui cpu`'s report (`Cpu.report`) names the features of the processor the program runs on, in its
own architecture's terms: on AArch64 `Fast.cpuBits` holds NEON, FEAT_SHA256 and FEAT_SHA512 in the
places of the x86 bits whose paths they take, and the report must not call them AVX-512 or SHA-NI. -/

/-- Does `s` contain `sub`? -/
def has (s sub : String) : Bool := Id.run do
  let a := s.toUTF8
  let b := sub.toUTF8
  let mut found := false
  let mut i := 0
  while !found && i + b.size <= a.size do
    let mut same := true
    let mut j := 0
    while same && j < b.size do
      if a[i + j]! != b[j]! then same := false
      j := j + 1
    if same then found := true
    i := i + 1
  return found

def main : IO Unit := do
  let r := Cpu.report
  let mut ok := true
  if Fast.a64 then
    ok := !has r "AVX" && !has r "SHA-NI" && !has r "BMI2" && has r "AdvSIMD" && has r "FEAT_SHA256" &&
      has r "FEAT_SHA512" && has r "sha512 " && has r "a64 yes"
  else if Fast.x86 || !Fast.compiled then
    ok := has r "AVX2" && has r "SHA-NI" && !has r "FEAT_" && !has r "a64 yes"
  else
    -- wasm32: no machine features, and the report must not name another architecture's
    ok := has r "wasm32" && !has r "AVX" && !has r "SHA-NI" && !has r "FEAT_" && has r "a64 no, x86 no"
  IO.println s!"the report names this architecture's features: {ok}"
  IO.println s!"and says which vector paths are taken: {has r "vector paths: wide "}"
