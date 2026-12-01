/-!
# The leanc runtime

Everything a compiled program needs at run time lives in this file, written
in Lean and compiled by leanc together with the program: the memory
allocator, growable arrays, strings, printing, panics.

There is no libc underneath. The only primitives are a handful of
*intrinsics* that leanc turns directly into machine instructions: raw memory
loads and stores, `rep movsb`, a few atomics, and `syscall`.

This file is also valid input for the official Lean toolchain (the
intrinsics are plain `opaque` constants there), so it can be type-checked
independently of leanc.

Heap object layouts (must match `leanc/gen.c`):

    constructor object   [0] refcount  [8] tag    [16 + 8*i] field i
    Array                [0] refcount  [8] size   [16] capacity  [24 + 8*i] element i
    ByteArray / String   [0] refcount  [8] size   [16] capacity  [24 + i]   byte i
-/

namespace Mem

@[extern "leanc_load8"] opaque load8 (addr : UInt64) : IO UInt64
@[extern "leanc_load16"] opaque load16 (addr : UInt64) : IO UInt64
@[extern "leanc_load32"] opaque load32 (addr : UInt64) : IO UInt64
@[extern "leanc_load64"] opaque load64 (addr : UInt64) : IO UInt64
@[extern "leanc_store8"] opaque store8 (addr val : UInt64) : IO Unit
@[extern "leanc_store16"] opaque store16 (addr val : UInt64) : IO Unit
@[extern "leanc_store32"] opaque store32 (addr val : UInt64) : IO Unit
@[extern "leanc_store64"] opaque store64 (addr val : UInt64) : IO Unit
/-- A load no later access may be done before (`ldar` on AArch64; on x86-64 every load is one). For
memory another process writes: read the index that says data is ready with this, then the data. -/
@[extern "leanc_load_acquire64"] opaque loadAcquire64 (addr : UInt64) : IO UInt64
/-- A store no earlier access may be done after (`stlr` on AArch64; on x86-64 every store is one). For
memory another process reads: write (or finish reading) the data, then the index that hands it over
with this. -/
@[extern "leanc_store_release64"] opaque storeRelease64 (addr val : UInt64) : IO Unit
/-- 32-bit load-acquire (`ldar w0, [x1]` on AArch64; `mov eax, [rcx]` on x86-64). Used by Linux
kernel shared rings (`AF_XDP` and `io_uring`). -/
@[extern "leanc_load_acquire32"] opaque loadAcquire32 (addr : UInt64) : IO UInt64
/-- 32-bit store-release (`stlr w0, [x1]` on AArch64; `mov [rcx], eax` on x86-64). Used by Linux
kernel shared rings (`AF_XDP` and `io_uring`). -/
@[extern "leanc_store_release32"] opaque storeRelease32 (addr val : UInt64) : IO Unit
/-- `rep movsb`: copies `n` bytes from `src` to `dst`. -/
@[extern "leanc_copy"] opaque copy (dst src n : UInt64) : IO Unit
/-- Copies `n` bytes between regions that do not overlap; quicker than `copy` for a few hundred bytes or fewer. -/
@[extern "leanc_move"] opaque move (dst src n : UInt64) : IO Unit
/-- How many of the `n` bytes at `addr`, from the first on, are zero. -/
@[extern "leanc_zerorun"] opaque zeroRun (addr n : UInt64) : IO UInt64
/-- How many of the `n` bytes at `addr`, from the first on, are not zero. -/
@[extern "leanc_plainrun"] opaque plainRun (addr n : UInt64) : IO UInt64
/-- `rep stosb`: fills `n` bytes at `dst` with `byte`. -/
@[extern "leanc_fill"] opaque fill (dst byte n : UInt64) : IO Unit
/-- `repe cmpsb`: true when the two `n`-byte regions are equal. -/
@[extern "leanc_memeq"] opaque eq (a b n : UInt64) : IO Bool
/-- `lock cmpxchg` on a 32-bit word. Returns the previous value. -/
@[extern "leanc_cas32"] opaque cas32 (addr expected new : UInt64) : IO UInt64
/-- `lock cmpxchg` on a 64-bit word. Returns the previous value. -/
@[extern "leanc_cas64"] opaque cas64 (addr expected new : UInt64) : IO UInt64
/-- `lock xadd` on a 64-bit word. Returns the previous value. -/
@[extern "leanc_xadd64"] opaque xadd64 (addr delta : UInt64) : IO UInt64
/-- `xchg` on a 32-bit word. Returns the previous value. -/
@[extern "leanc_xchg32"] opaque xchg32 (addr val : UInt64) : IO UInt64
/-- The `pause` spin-loop hint. -/
@[extern "leanc_pause"] opaque pause : IO Unit
@[extern "leanc_rdtsc"] opaque rdtsc : IO UInt64
/-- Calls the machine code at `addr`, which finds `a`, `b` and `c` in rdi, rsi and rdx, and must leave
rbx, rbp, rsp and r12-r15 as it found them. Returns what it leaves in rax. -/
@[extern "leanc_call"] opaque call (addr a b c : UInt64) : IO UInt64
/-- SHA-256's compression function, by the processor's SHA instructions: folds `blocks` 64-byte blocks
at `data` into the eight 32-bit words at `state`. -/
@[extern "leanc_sha256"] opaque sha256 (state data blocks : UInt64) : IO Unit

end Mem

namespace Sys

/-- The raw `syscall` instruction: number in rax, arguments in rdi, rsi, rdx, r10, r8, r9. -/
@[extern "leanc_syscall"] opaque syscall (n a b c d e f : UInt64) : IO UInt64

end Sys

namespace Rt

/-- Address of a string object (borrowed). -/
@[extern "leanc_ptr"] opaque strAddr (s : @& String) : UInt64

/-- An address in the zero-initialised runtime page. `leanc` makes it a constant for the target it compiles
for: the page is at `0x20000000` on Linux (BSS_BASE in leanc.h) and at 1 TiB on macOS, whose low 4 GiB
is reserved. -/
def page (off : UInt64) : UInt64 := 0x20000000 + off

-- Fixed addresses inside the runtime page.
def bss : UInt64 := page 0
def heapCur : UInt64 := page 0x8
def heapEnd : UInt64 := page 0x10
def scratch : UInt64 := page 0x40
def memoTable : UInt64 := page 0x18
-- (page 0x20 is the x86-64 kernels' own: which form of `Fast.mulMont381` CPUID chose; page 0x28 too:
-- whether the system keeps the AVX state, noted by `Fast.cpuBits` for the SHA routine; see leanc/gen.c)
def freeLists : UInt64 := page 0x100
def chunkSize : UInt64 := 0x400000
def bigThreshold : UInt64 := 0x100000
def hugeThreshold : UInt64 := 0x4000000
def errorFloor : UInt64 := 0xFFFFFFFFFFFFF000

def exit (code : UInt64) : IO Unit := do
  let _ ← Sys.syscall 231 code 0 0 0 0 0
  pure ()

def writeAll (fd p len : UInt64) : IO Unit := do
  let mut off : UInt64 := 0
  while off < len do
    let r ← Sys.syscall 1 fd (p + off) (len - off) 0 0 0
    if r == 0xFFFFFFFFFFFFFFFC then
      continue
    if r == 0 || r > errorFloor then
      return
    off := off + r

def errStr (s : String) : IO Unit := do
  let p := strAddr s
  let n ← Mem.load64 (p + 8)
  writeAll 2 (p + 24) n

/-- Formats `n` in decimal, right-aligned so that it ends at `scratch + 32`.
Returns the address of the first digit. -/
def fmtNat (n : UInt64) : IO UInt64 := do
  let mut v := n
  let mut p := scratch + 32
  if v == 0 then
    p := p - 1
    Mem.store8 p 48
  while v != 0 do
    p := p - 1
    Mem.store8 p (48 + v % 10)
    v := v / 10
  return p

def errNat (n : UInt64) : IO Unit := do
  let p ← fmtNat n
  writeAll 2 p (scratch + 32 - p)

def panic (kind line : UInt64) : IO Unit := do
  errStr "leanc panic: "
  if kind == 1 then
    errStr "index out of bounds"
  else if kind == 2 then
    errStr "Nat overflow (leanc represents Nat as an unsigned 64-bit word)"
  else if kind == 3 then
    errStr "non-exhaustive match"
  else if kind == 4 then
    errStr "Option.get! on none"
  else if kind == 6 then
    errStr "String.toNat! on a non-numeric string"
  else if kind == 7 then
    errStr "out of memory"
  else if kind == 8 then
    errStr "String.fromUTF8!: invalid UTF-8 string"
  else
    errStr "internal error"
  errStr " (line "
  errNat line
  errStr ")\n"
  exit 101

def panicMsg (msg line : UInt64) : IO Unit := do
  errStr "leanc panic: "
  let n ← Mem.load64 (msg + 8)
  writeAll 2 (msg + 24) n
  errStr " (line "
  errNat line
  errStr ")\n"
  exit 101

-- ---------------------------------------------------------------- allocator
--
-- Segregated free lists. Requests up to 1 KiB use exact 16-byte classes,
-- larger ones power-of-two classes. Up to 1 MiB they are carved from chunks;
-- from there to 64 MiB each is mapped on its own and, when freed, kept for
-- the next request of its class (a fresh mapping costs a page fault for
-- every page touched, which for buffers of megabytes that live for a moment
-- is most of their cost). Anything larger goes straight to mmap/munmap.
-- `free` is always told the size that was requested, so objects carry no
-- allocator header.

def mmapAnon (len : UInt64) : IO UInt64 := do
  let p ← Sys.syscall 9 0 len 3 0x22 0xFFFFFFFFFFFFFFFF 0
  if p > errorFloor then
    panic 7 0
  return p

def largeClass (sz : UInt64) : UInt64 := Id.run do
  let mut c : UInt64 := 2048
  while c < sz do
    c := c <<< 1
  return c

def largeSlot (cls : UInt64) : UInt64 := Id.run do
  let mut i : UInt64 := 65
  let mut c : UInt64 := 2048
  while c < cls do
    c := c <<< 1
    i := i + 1
  return freeLists + i * 8

/-- Carves `cls` bytes off the current chunk, starting a new chunk if needed. -/
def bump (cls : UInt64) : IO UInt64 := do
  let cur ← Mem.load64 heapCur
  let endp ← Mem.load64 heapEnd
  if cur != 0 && cur + cls <= endp then
    Mem.store64 heapCur (cur + cls)
    return cur
  let chunk ← mmapAnon chunkSize
  Mem.store64 heapCur (chunk + cls)
  Mem.store64 heapEnd (chunk + chunkSize)
  return chunk

def alloc (size : UInt64) : IO UInt64 := do
  let sz := if size == 0 then 16 else (size + 15) &&& 0xFFFFFFFFFFFFFFF0
  if sz <= 1024 then
    let slot := freeLists + (sz >>> 1)
    let head ← Mem.load64 slot
    if head != 0 then
      let next ← Mem.load64 head
      Mem.store64 slot next
      return head
    let p ← bump sz
    return p
  -- From here on, objects are placed so that the bytes of an array (which start 24 bytes in) begin on a
  -- 64-byte boundary: a vector instruction then never straddles two cache lines.
  if sz > hugeThreshold then
    let p ← mmapAnon (((sz + 4095) &&& errorFloor) + 4096)
    return p + 40
  let cls := largeClass sz
  let slot := largeSlot cls
  let head ← Mem.load64 slot
  if head != 0 then
    let next ← Mem.load64 head
    Mem.store64 slot next
    return head
  if sz >= bigThreshold then
    let p ← mmapAnon (cls + 4096)
    return p + 40
  let p ← bump (cls + 64)
  return ((p + 87) &&& 0xFFFFFFFFFFFFFFC0) - 24

def free (p size : UInt64) : IO Unit := do
  let sz := if size == 0 then 16 else (size + 15) &&& 0xFFFFFFFFFFFFFFF0
  if sz <= 1024 then
    let slot := freeLists + (sz >>> 1)
    let head ← Mem.load64 slot
    Mem.store64 p head
    Mem.store64 slot p
    return
  if sz > hugeThreshold then
    let _ ← Sys.syscall 11 (p - 40) (((sz + 4095) &&& errorFloor) + 4096) 0 0 0 0
    return
  let slot := largeSlot (largeClass sz)
  let head ← Mem.load64 slot
  Mem.store64 p head
  Mem.store64 slot p

-- ------------------------------------------------------- ByteArray / String

/-- `w` bytes at `idx` as a little-endian number, for a read that runs past the end of the array: the
bytes that are not there count as zero. (A read that fits is a single instruction and never comes here.) -/
def baLe (b idx w : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (b + 8)
  let mut v : UInt64 := 0
  if idx < size then
    let mut i : UInt64 := 0
    while i < w && i < size - idx do
      let x ← Mem.load8 (b + 24 + idx + i)
      v := v ||| (x <<< (8 * i))
      i := i + 1
  return v

def baNew (cap : UInt64) : IO UInt64 := do
  let p ← alloc (24 + cap)
  Mem.store64 p 1
  Mem.store64 (p + 8) 0
  Mem.store64 (p + 16) cap
  return p

def baEmpty : IO UInt64 := baNew 0

/-- Gives up one reference to a byte array. -/
def baRelease (p : UInt64) : IO Unit := do
  let rc ← Mem.load64 p
  if rc == 1 then
    let cap ← Mem.load64 (p + 16)
    free p (24 + cap)
  else
    Mem.store64 p (rc - 1)

def baPush (p v : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 p
  let size ← Mem.load64 (p + 8)
  let cap ← Mem.load64 (p + 16)
  if rc == 1 && size < cap then
    Mem.store8 (p + 24 + size) v
    Mem.store64 (p + 8) (size + 1)
    return p
  -- (a shared array that still has room is copied at its size: only a full one grows)
  let ncap : UInt64 := if size < cap then cap else if cap < 16 then 32 else cap * 2
  let q ← baNew ncap
  Mem.copy (q + 24) (p + 24) size
  Mem.store8 (q + 24 + size) v
  Mem.store64 (q + 8) (size + 1)
  baRelease p
  return q

/-- Appends the low `w` bytes (2, 4 or 8) of `v`, least significant first: one store when the array is
ours alone and has the room, byte by byte through `baPush` otherwise. -/
def baPushLe (p v w : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 p
  let size ← Mem.load64 (p + 8)
  let cap ← Mem.load64 (p + 16)
  if rc == 1 && size + w <= cap then
    if w == 8 then
      Mem.store64 (p + 24 + size) v
    else if w == 4 then
      Mem.store32 (p + 24 + size) v
    else
      Mem.store16 (p + 24 + size) v
    Mem.store64 (p + 8) (size + w)
    return p
  let mut q := p
  let mut i : UInt64 := 0
  while i < w do
    q ← baPush q ((v >>> (8 * i)) &&& 0xFF)
    i := i + 1
  return q

def baPush16 (p v : UInt64) : IO UInt64 := baPushLe p v 2
def baPush32 (p v : UInt64) : IO UInt64 := baPushLe p v 4
def baPush64 (p v : UInt64) : IO UInt64 := baPushLe p v 8

/-- Copies `n` bytes. A short copy (an address, a number) goes eight bytes at a time: `rep movsb` has a
start-up cost that is most of what a short copy costs. Long, tiny or overlapping ones are left to it. -/
def copyBytes (dst src n : UInt64) : IO Unit := do
  if dst < src + n && src < dst + n then
    Mem.copy dst src n
  else
    Mem.move dst src n

/-- `a ++ b`: consumes `a`, borrows `b`. Appends in place when `a` is unique. -/
def baAppend (a b : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 a
  let sa ← Mem.load64 (a + 8)
  let cap ← Mem.load64 (a + 16)
  let sb ← Mem.load64 (b + 8)
  if rc == 1 && sa + sb <= cap then
    copyBytes (a + 24 + sa) (b + 24) sb
    Mem.store64 (a + 8) (sa + sb)
    return a
  let need := sa + sb
  let ncap : UInt64 := if rc == 1 && cap * 2 > need then cap * 2 else need
  let q ← baNew ncap
  Mem.copy (q + 24) (a + 24) sa
  Mem.copy (q + 24 + sa) (b + 24) sb
  Mem.store64 (q + 8) need
  baRelease a
  return q

/-- Appends `n` zero bytes. -/
def baPushZeros (p n : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 p
  let size ← Mem.load64 (p + 8)
  let cap ← Mem.load64 (p + 16)
  if rc == 1 && size + n <= cap then
    Mem.fill (p + 24 + size) 0 n
    Mem.store64 (p + 8) (size + n)
    return p
  let need := size + n
  let ncap : UInt64 := if rc == 1 && cap * 2 > need then cap * 2 else need
  let q ← baNew ncap
  Mem.copy (q + 24) (p + 24) size
  Mem.fill (q + 24 + size) 0 n
  Mem.store64 (q + 8) need
  baRelease p
  return q

/-- `n` zero bytes, in an array with room for `cap` (or `n`, if that is more). -/
def baZeroed (n cap : UInt64) : IO UInt64 := do
  let q ← baNew (if cap > n then cap else n)
  Mem.fill (q + 24) 0 n
  Mem.store64 (q + 8) n
  return q

def baExtract (b start stop : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (b + 8)
  let e : UInt64 := if stop < size then stop else size
  if start >= e then
    let q ← baNew 0
    return q
  let n := e - start
  let q ← baNew n
  copyBytes (q + 24) (b + 24 + start) n
  Mem.store64 (q + 8) n
  return q

def baEq (a b : UInt64) : IO Bool := do
  -- the very same array (an account nobody changed is compared with itself)
  if a == b then
    return true
  let sa ← Mem.load64 (a + 8)
  let sb ← Mem.load64 (b + 8)
  if sa != sb then
    return false
  -- two different arrays usually differ at once: look at their first eight bytes before anything slower
  if sa >= 8 then
    let x ← Mem.load64 (a + 24)
    let y ← Mem.load64 (b + 24)
    if x != y then
      return false
    if sa == 32 then
      -- an address or a hash: three more words
      let x1 ← Mem.load64 (a + 32)
      let y1 ← Mem.load64 (b + 32)
      let x2 ← Mem.load64 (a + 40)
      let y2 ← Mem.load64 (b + 40)
      let x3 ← Mem.load64 (a + 48)
      let y3 ← Mem.load64 (b + 48)
      return x1 == y1 && x2 == y2 && x3 == y3
  Mem.eq (a + 24) (b + 24) sa

/-- `Fast.sameAt`: whether `n` bytes of `b` from `o` equal `n` bytes of `c` from `p`. -/
def baSameAt (b o c p n : UInt64) : IO Bool := do
  let sb ← Mem.load64 (b + 8)
  let sc ← Mem.load64 (c + 8)
  if n > sb || o > sb - n || n > sc || p > sc - n then
    return false
  Mem.eq (b + 24 + o) (c + 24 + p) n

def baIsEmpty (b : UInt64) : IO Bool := do
  let size ← Mem.load64 (b + 8)
  return size == 0

/-- Returns an array equal to `p` that nobody else references. -/
def baUnique (p : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 p
  if rc == 1 then
    return p
  let size ← Mem.load64 (p + 8)
  let q ← baNew size
  Mem.copy (q + 24) (p + 24) size
  Mem.store64 (q + 8) size
  Mem.store64 p (rc - 1)
  return q

/-- `ByteArray.copySlice src srcOff dest destOff len`, same result as Lean's:
`dest[0:destOff] ++ src[srcOff:srcOff+len] ++ dest[destOff + min len (src.size - srcOff):]`. -/
def baCopySlice (src srcOff dest destOff len : UInt64) : IO UInt64 := do
  let ssz ← Mem.load64 (src + 8)
  let dsz ← Mem.load64 (dest + 8)
  let s0 : UInt64 := if srcOff < ssz then srcOff else ssz
  let avail := ssz - s0
  let n : UInt64 := if len < avail then len else avail
  let d0 : UInt64 := if destOff < dsz then destOff else dsz
  -- the tail starts at destOff + n, a sum Lean takes exactly: never formed when it could pass 2^64
  let tailStart := d0 + n
  let tailLen : UInt64 := if destOff < dsz && n < dsz - destOff then dsz - destOff - n else 0
  let total := d0 + n + tailLen
  let rc ← Mem.load64 dest
  let cap ← Mem.load64 (dest + 16)
  -- in place when the array is ours alone and has the room: overwriting, or appending at its end
  if rc == 1 && total <= cap && d0 == destOff then
    copyBytes (dest + 24 + d0) (src + 24 + s0) n
    Mem.store64 (dest + 8) total
    return dest
  -- (room to spare when growing our own array, so that repeated appends do not copy it each time)
  let q ← baNew (if rc == 1 && total > dsz && cap * 2 > total then cap * 2 else total)
  Mem.copy (q + 24) (dest + 24) d0
  Mem.copy (q + 24 + d0) (src + 24 + s0) n
  Mem.copy (q + 24 + d0 + n) (dest + 24 + tailStart) tailLen
  Mem.store64 (q + 8) total
  baRelease dest
  return q

-- -------------------------------------------------------------------- Array

def arrNew (cap : UInt64) : IO UInt64 := do
  let p ← alloc (24 + cap * 8)
  Mem.store64 p 1
  Mem.store64 (p + 8) 0
  Mem.store64 (p + 16) cap
  return p

/-- Adds one reference to each of the first `n` elements (they are pointers). -/
def incElems (p n : UInt64) : IO Unit := do
  let mut i : UInt64 := 0
  while i < n do
    let e ← Mem.load64 (p + 24 + i * 8)
    let rc ← Mem.load64 e
    Mem.store64 e (rc + 1)
    i := i + 1

def arrUnique (p isPtr : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 p
  if rc == 1 then
    return p
  let size ← Mem.load64 (p + 8)
  let q ← arrNew size
  Mem.copy (q + 24) (p + 24) (size * 8)
  Mem.store64 (q + 8) size
  if isPtr != 0 then
    incElems q size
  Mem.store64 p (rc - 1)
  return q

/-- `Fast.zeroRun`: how many bytes of `b` from `i` on are zero, looking no further than `stop`. -/
def baZeroRun (b i stop : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (b + 8)
  let last := if stop < size then stop else size
  if i >= last then
    return 0
  let n ← Mem.zeroRun (b + 24 + i) (last - i)
  return n

/-- `Fast.plainRun`: how many bytes of `b` from `i` on are not zero, looking no further than `stop`. -/
def baPlainRun (b i stop : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (b + 8)
  let last := if stop < size then stop else size
  if i >= last then
    return 0
  let n ← Mem.plainRun (b + 24 + i) (last - i)
  return n

/-- `Fast.sha256Blocks`: the state (32 bytes) after `blocks` 64-byte blocks of `data` from `off`. -/
def sha256Blocks (state data off blocks : UInt64) : IO UInt64 := do
  let st ← baUnique state
  let ssz ← Mem.load64 (st + 8)
  let dsz ← Mem.load64 (data + 8)
  if ssz < 32 || blocks > dsz / 64 || off > dsz - 64 * blocks then
    panic 1 0
  Mem.sha256 (st + 24) (data + 24 + off) blocks
  return st

/-- The slot of the table behind `Fast.remembered` where a 32-byte key belongs: 65,536 slots of 48 bytes
(the key, the value, a spare word), in memory asked for the first time it is used. A slot holds the
last key that landed in it. -/
def memoSlot (key : UInt64) : IO UInt64 := do
  let mut t ← Mem.load64 memoTable
  if t == 0 then
    t ← mmapAnon 3145728
    Mem.store64 memoTable t
  let h ← Mem.load64 (key + 24)
  return t + ((h ^^^ (h >>> 29)) &&& 0xFFFF) * 48

/-- `Fast.remembered`: the value noted under this key, or 0. -/
def memoGet (key : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (key + 8)
  if size != 32 then
    return 0
  let slot ← memoSlot key
  let same ← Mem.eq slot (key + 24) 32
  if !same then
    return 0
  let value ← Mem.load64 (slot + 32)
  return value

/-- `Fast.remember`: notes a value under a key, and returns it. -/
def memoPut (key value : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (key + 8)
  if size != 32 then
    return value
  let slot ← memoSlot key
  Mem.copy slot (key + 24) 32
  Mem.store64 (slot + 32) value
  return value

/-- `Fast.codeLoad`: a copy of an array's bytes in memory that may be executed (and no longer written);
its address, or 0 if the system will not give such memory. -/
def codeLoad (code : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (code + 8)
  if size == 0 then
    return 0
  let len := (size + 4095) &&& errorFloor
  let p ← Sys.syscall 9 0 len 3 0x22 0xFFFFFFFFFFFFFFFF 0
  if p >= errorFloor then
    return 0
  Mem.copy p (code + 24) size
  let r ← Sys.syscall 10 p len 5 0 0 0
  if r != 0 then
    let _ ← Sys.syscall 11 p len 0 0 0 0
    return 0
  return p

/-- `Fast.run`: calls the code at `addr` with the addresses of the contents of `cpu` (64-bit words),
`mem` and `ro` (bytes). The code may change the first two, so each is first made the only reference
to its array. Returns the pair of them. -/
def codeRun (addr cpu mem ro : UInt64) : IO UInt64 := do
  let cpu ← arrUnique cpu 0
  let mem ← baUnique mem
  let _ ← Mem.call addr (cpu + 24) (mem + 24) (ro + 24)
  let pair ← alloc 32
  Mem.store64 pair 1
  Mem.store64 (pair + 8) 0
  Mem.store64 (pair + 16) cpu
  Mem.store64 (pair + 24) mem
  return pair

def arrPush (p v isPtr : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 p
  let size ← Mem.load64 (p + 8)
  let cap ← Mem.load64 (p + 16)
  if rc == 1 && size < cap then
    Mem.store64 (p + 24 + size * 8) v
    Mem.store64 (p + 8) (size + 1)
    return p
  -- (a shared array that still has room is copied at its size: only a full one grows; doubling a
  -- shared array on every push would double its capacity each time, whatever it held)
  let ncap : UInt64 := if size < cap then cap else if cap < 4 then 8 else cap * 2
  let q ← arrNew ncap
  Mem.copy (q + 24) (p + 24) (size * 8)
  Mem.store64 (q + 24 + size * 8) v
  Mem.store64 (q + 8) (size + 1)
  if rc == 1 then
    -- the elements moved to the new array; only the old shell goes away
    free p (24 + cap * 8)
  else
    if isPtr != 0 then
      incElems q size
    Mem.store64 p (rc - 1)
  return q

/-- `Array.replicate n v`. Borrows `v`; adds `n` references to it if it is a pointer. -/
def arrReplicate (n v isPtr : UInt64) : IO UInt64 := do
  let q ← arrNew n
  let mut i : UInt64 := 0
  while i < n do
    Mem.store64 (q + 24 + i * 8) v
    i := i + 1
  Mem.store64 (q + 8) n
  if isPtr != 0 then
    let rc ← Mem.load64 v
    Mem.store64 v (rc + n)
  return q

/-- Copy of a constructor object for a functional update on a shared value.
`mask` has bit `i` set when field `i` holds a pointer. -/
def objUnique (p nfields mask : UInt64) : IO UInt64 := do
  let rc ← Mem.load64 p
  if rc == 1 then
    return p
  let q ← alloc (16 + nfields * 8)
  Mem.copy q p (16 + nfields * 8)
  Mem.store64 q 1
  let mut i : UInt64 := 0
  while i < nfields do
    if (mask >>> i) &&& 1 != 0 then
      let f ← Mem.load64 (q + 16 + i * 8)
      let frc ← Mem.load64 f
      Mem.store64 f (frc + 1)
    i := i + 1
  Mem.store64 p (rc - 1)
  return q

-- ------------------------------------------------------------------ strings

def natToString (n : UInt64) : IO UInt64 := do
  let p ← fmtNat n
  let len := scratch + 32 - p
  let s ← baNew len
  Mem.copy (s + 24) p len
  Mem.store64 (s + 8) len
  return s

def boolToString (b : UInt64) : IO UInt64 := do
  let s ← baNew 8
  if b != 0 then
    Mem.store32 (s + 24) 0x65757274
    Mem.store64 (s + 8) 4
  else
    Mem.store32 (s + 24) 0x736c6166
    Mem.store8 (s + 28) 0x65
    Mem.store64 (s + 8) 5
  return s

/-- Appends the UTF-8 encoding of code point `c`. -/
def strPush (s c : UInt64) : IO UInt64 := do
  if c < 0x80 then
    let r ← baPush s c
    return r
  let b0 := c &&& 0x3F
  let b1 := (c >>> 6) &&& 0x3F
  let b2 := (c >>> 12) &&& 0x3F
  if c < 0x800 then
    let r ← baPush s (0xC0 ||| b1)
    let r ← baPush r (0x80 ||| b0)
    return r
  if c < 0x10000 then
    let r ← baPush s (0xE0 ||| b2)
    let r ← baPush r (0x80 ||| b1)
    let r ← baPush r (0x80 ||| b0)
    return r
  let b3 := c >>> 18
  let r ← baPush s (0xF0 ||| b3)
  let r ← baPush r (0x80 ||| b2)
  let r ← baPush r (0x80 ||| b1)
  let r ← baPush r (0x80 ||| b0)
  return r

def strSingleton (c : UInt64) : IO UInt64 := do
  let s ← baNew 8
  strPush s c

/-- `ByteArray.validateUTF8`: the bytes are a sequence of Unicode scalar values in UTF-8, each in its
shortest form (no overlong forms, no surrogates, nothing past 0x10FFFF, no sequence cut short).
ASCII is taken eight bytes at a time. -/
def utf8Valid (b : UInt64) : IO Bool := do
  let size ← Mem.load64 (b + 8)
  let p := b + 24
  let mut i : UInt64 := 0
  while i < size do
    if i + 8 <= size then
      let w ← Mem.load64 (p + i)
      if w &&& 0x8080808080808080 == 0 then
        i := i + 8
        continue
    let c ← Mem.load8 (p + i)
    if c < 0x80 then
      i := i + 1
      continue
    -- the length of the sequence, and the range its second byte must be in
    let mut n : UInt64 := 0
    let mut lo : UInt64 := 0x80
    let mut hi : UInt64 := 0xBF
    if c >= 0xC2 && c <= 0xDF then
      n := 2
    else if c >= 0xE0 && c <= 0xEF then
      n := 3
      if c == 0xE0 then
        lo := 0xA0
      if c == 0xED then
        hi := 0x9F
    else if c >= 0xF0 && c <= 0xF4 then
      n := 4
      if c == 0xF0 then
        lo := 0x90
      if c == 0xF4 then
        hi := 0x8F
    else
      return false
    if size - i < n then
      return false
    let c1 ← Mem.load8 (p + i + 1)
    if c1 < lo || c1 > hi then
      return false
    let mut k : UInt64 := 2
    while k < n do
      let ck ← Mem.load8 (p + i + k)
      if ck &&& 0xC0 != 0x80 then
        return false
      k := k + 1
    i := i + n
  return true

/-- `String.fromUTF8!`: the same bytes as a string, or Lean's panic when they are not UTF-8. -/
def strFromUTF8 (b : UInt64) : IO UInt64 := do
  let ok ← utf8Valid b
  if !ok then
    panic 8 0
  return b

/-- Number of code points: bytes that are not UTF-8 continuation bytes. -/
def strLength (s : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (s + 8)
  let mut n : UInt64 := 0
  let mut i : UInt64 := 0
  while i < size do
    let b ← Mem.load8 (s + 24 + i)
    if b &&& 0xC0 != 0x80 then
      n := n + 1
    i := i + 1
  return n

def strToNat (s : UInt64) : IO UInt64 := do
  let size ← Mem.load64 (s + 8)
  if size == 0 then
    panic 6 0
  let mut n : UInt64 := 0
  let mut i : UInt64 := 0
  while i < size do
    let b ← Mem.load8 (s + 24 + i)
    if b < 48 || b > 57 then
      panic 6 0
    let d := b - 48
    -- n * 10 + d must fit in 64 bits: Nat never wraps
    if n > (18446744073709551615 - d) / 10 then
      panic 2 0
    n := n * 10 + d
    i := i + 1
  return n

-- ----------------------------------------------------------------------- IO

def print (s : UInt64) : IO Unit := do
  let n ← Mem.load64 (s + 8)
  writeAll 1 (s + 24) n

def eprint (s : UInt64) : IO Unit := do
  let n ← Mem.load64 (s + 8)
  writeAll 2 (s + 24) n

/-- Writes the string and a newline with a single `write`, so lines from
different processes never interleave. -/
def putLine (fd s : UInt64) : IO Unit := do
  let n ← Mem.load64 (s + 8)
  let buf ← alloc (n + 1)
  Mem.copy buf (s + 24) n
  Mem.store8 (buf + n) 10
  writeAll fd buf (n + 1)
  free buf (n + 1)

def println (s : UInt64) : IO Unit := putLine 1 s

def eprintln (s : UInt64) : IO Unit := putLine 2 s

def monoNs : IO UInt64 := do
  let ts := scratch + 64
  let _ ← Sys.syscall 228 1 ts 0 0 0 0
  let sec ← Mem.load64 ts
  let nsec ← Mem.load64 (ts + 8)
  return sec * 1000000000 + nsec

def monoMs : IO UInt64 := do
  let ns ← monoNs
  return ns / 1000000

def sleepMs (ms : UInt64) : IO Unit := do
  let ts := scratch + 64
  Mem.store64 ts (ms / 1000)
  Mem.store64 (ts + 8) ((ms % 1000) * 1000000)
  let _ ← Sys.syscall 35 ts 0 0 0 0 0
  pure ()

def randomBytes (n : UInt64) : IO UInt64 := do
  let b ← baNew n
  let mut got : UInt64 := 0
  while got < n do
    let r ← Sys.syscall 318 (b + 24 + got) (n - got) 0 0 0 0
    if r == 0xFFFFFFFFFFFFFFFC then
      continue
    if r > errorFloor then
      panic 0 0
    got := got + r
  Mem.store64 (b + 8) n
  return b

/-- `IO.FS.readBinFile`: the whole file as a fresh byte array. Exits with a
message if the file cannot be opened (the official runtime raises an error). -/
def readFile (path : UInt64) : IO UInt64 := do
  let n ← Mem.load64 (path + 8)
  let cpath ← alloc (n + 1)
  Mem.copy cpath (path + 24) n
  Mem.store8 (cpath + n) 0
  let fd ← Sys.syscall 2 cpath 0 0 0 0 0
  free cpath (n + 1)
  if fd > errorFloor then
    errStr "cannot read file: "
    writeAll 2 (path + 24) n
    errStr "\n"
    exit 1
  let mut buf ← baNew 65536
  repeat
    let size ← Mem.load64 (buf + 8)
    let cap ← Mem.load64 (buf + 16)
    if size == cap then
      let bigger ← baNew (cap * 2)
      Mem.copy (bigger + 24) (buf + 24) size
      Mem.store64 (bigger + 8) size
      free buf (24 + cap)
      buf := bigger
    else
      let r ← Sys.syscall 0 fd (buf + 24 + size) (cap - size) 0 0 0
      if r == 0xFFFFFFFFFFFFFFFC then
        continue
      if r == 0 || r > errorFloor then
        break
      Mem.store64 (buf + 8) (size + r)
  let _ ← Sys.syscall 3 fd 0 0 0 0 0
  return buf

def argc : IO UInt64 := do
  let sp ← Mem.load64 bss
  Mem.load64 sp

/-- Command-line argument `i` as a fresh string object. -/
def argv (i : UInt64) : IO UInt64 := do
  let sp ← Mem.load64 bss
  let cstr ← Mem.load64 (sp + 8 + i * 8)
  let mut len : UInt64 := 0
  repeat
    let c ← Mem.load8 (cstr + len)
    if c == 0 then
      break
    len := len + 1
  let s ← baNew len
  Mem.copy (s + 24) cstr len
  Mem.store64 (s + 8) len
  return s

end Rt
