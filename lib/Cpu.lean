import Fast
import Fmt

/-!
# What the processor offers

Names for the bits of `Fast.cpuBits`, which `leanc` compiles to `cpuid`:
leaf 7, sub-leaf 0, with `ebx` in the low 32 bits and `ecx` in the high 32.
No new intrinsic is involved; these are ordinary Lean over that one word.

What `leanc` already accounts for: if the processor has no leaf 7, the word
is 0. If the operating system does not save the 512-bit registers (`xgetbv`;
on macOS, which gives them to a thread only when it first uses them, if the
system will not), it clears AVX-512 F, DQ, IFMA, BW and VL in `ebx`; if it
does not save the 256-bit ones, AVX2 as well (SHA-NI stays: its routine needs
no AVX, and Goldmont, Goldmont Plus and Tremont have it without). It does not clear the
`ecx` bits, so the AVX-512 extensions that live there (VBMI, VBMI2) are
reported only together with AVX-512F here. VAES,
VPCLMULQDQ and GFNI also have 256-bit (VEX) forms, so they are reported as
the processor states them.

On AArch64 the word is not CPUID's: `rt/Darwin.lean` and `rt/LinuxArm.lean`
put NEON, FEAT_SHA256 and FEAT_SHA512 in the bits of the x86 paths they
take, so the x86 names below mean nothing there (`report` asks `Fast.a64`).

Under the official toolchain `Fast.cpuBits` is all ones and every answer
below is `true`: check `Fast.compiled` before believing them.
-/

namespace Cpu

@[inline] def has (bit : UInt64) : Bool := Fast.cpuBits &&& ((1 : UInt64) <<< bit) != 0

/-- AVX2 (`ebx` bit 5). -/
def avx2 : Bool := has 5
/-- BMI2 (`ebx` bit 8): `shlx`, `shrx`, `mulx`. -/
def bmi2 : Bool := has 8
/-- ADX (`ebx` bit 19): `adcx`, `adox` (paired with BMI2 `mulx` in `Fast.mulMont381`). -/
def adx : Bool := has 19
/-- AVX-512 Foundation (`ebx` bit 16). -/
def avx512f : Bool := has 16
/-- AVX-512 DQ (`ebx` bit 17). -/
def avx512dq : Bool := has 17
/-- AVX-512 IFMA (`ebx` bit 21): 52-bit multiply-add, the field-arithmetic workhorse. -/
def avx512ifma : Bool := has 21
/-- SHA-NI (`ebx` bit 29). -/
def shaNi : Bool := has 29
/-- AVX-512 BW (`ebx` bit 30). -/
def avx512bw : Bool := has 30
/-- AVX-512 VL (`ebx` bit 31). -/
def avx512vl : Bool := has 31
/-- AVX-512 VBMI (`ecx` bit 1). -/
def avx512vbmi : Bool := avx512f && has 33
/-- AVX-512 VBMI2 (`ecx` bit 6). -/
def avx512vbmi2 : Bool := avx512f && has 38
/-- GFNI (`ecx` bit 8). -/
def gfni : Bool := has 40
/-- VAES (`ecx` bit 9). -/
def vaes : Bool := has 41
/-- VPCLMULQDQ (`ecx` bit 10). -/
def vpclmulqdq : Bool := has 42

def mark (b : Bool) : String := if b then "yes" else "no"

def line (name : String) (b : Bool) : String := s!"  {Fmt.padRight name 12}{mark b}\n"

/-- The AArch64 features behind `Fast.cpuBits` there (`rt/Darwin.lean`, `rt/LinuxArm.lean`), which keeps
them in the places of the x86 bits whose paths they take: Advanced SIMD for the 64-byte vector
operations (four NEON registers each), FEAT_SHA256 for `Fast.sha`, FEAT_SHA512 for `Fast.sha512`. -/
def neon : Bool := Fast.wide
def featSha256 : Bool := Fast.sha
def featSha512 : Bool := Fast.sha512
def featCrc32 : Bool := Fast.crc32
def featAes : Bool := Fast.aes
def featPmull : Bool := Fast.pmull

/-- What `leansui cpu` prints: this processor's features in its own architecture's terms, and the paths
`Fast` takes. -/
def report : String := Id.run do
  let mut r := if !Fast.compiled then
      "cpu features: not compiled by leanc, so these are Fast.cpuBits' defaults, not this machine:\n"
    else if Fast.a64 then "cpu features (as leanc sees them, AArch64):\n"
    else if Fast.x86 then "cpu features (as leanc sees them, x86-64):\n"
    else "cpu features (as leanc sees them, wasm32): none; every Fast operation runs its portable Lean definition\n"
  if Fast.compiled && !Fast.a64 && !Fast.x86 then
    -- wasm32: the host gives no processor features to a module; Fast.cpuBits is 0 there
    r := r ++ s!"vector paths: wide {mark Fast.wide}, ifma {mark Fast.ifma}, sha {mark Fast.sha}, sha512 {mark Fast.sha512}, crc32 {mark Fast.crc32}, aes {mark Fast.aes}, pmull {mark Fast.pmull}, quick {mark Fast.quick}, a64 no, x86 no\n"
  else if Fast.a64 then
    r := r ++ line "AdvSIMD" neon
    r := r ++ line "FEAT_SHA256" featSha256
    r := r ++ line "FEAT_SHA512" featSha512
    r := r ++ line "FEAT_CRC32" featCrc32
    r := r ++ line "FEAT_AES" featAes
    r := r ++ line "FEAT_PMULL" featPmull
    r := r ++ s!"vector paths: wide {mark Fast.wide}, ifma {mark Fast.ifma}, sha {mark Fast.sha}, sha512 {mark Fast.sha512}, crc32 {mark Fast.crc32}, aes {mark Fast.aes}, pmull {mark Fast.pmull}, quick {mark Fast.quick}, a64 {mark Fast.a64}\n"
  else
    r := r ++ line "AVX2" avx2
    r := r ++ line "BMI2" bmi2
    r := r ++ line "ADX" adx
    r := r ++ line "AVX-512F" avx512f
    r := r ++ line "AVX-512BW" avx512bw
    r := r ++ line "AVX-512VL" avx512vl
    r := r ++ line "IFMA" avx512ifma
    r := r ++ line "VBMI" avx512vbmi
    r := r ++ line "VBMI2" avx512vbmi2
    r := r ++ line "GFNI" gfni
    r := r ++ line "VAES" vaes
    r := r ++ line "VPCLMULQDQ" vpclmulqdq
    r := r ++ line "SHA-NI" shaNi
    r := r ++ s!"vector paths: wide {mark Fast.wide}, ifma {mark Fast.ifma}, sha {mark Fast.sha}, quick {mark Fast.quick}, x86 {mark Fast.x86}\n"
  return r

end Cpu
