import Sui.Convert

/-! The blob a conversion makes is bounded before it is built.

The effects may list one object's key any number of times (a V2 effects' `changed_objects` is a
vector), and the blob copies the whole object for each listing: a proto of about `s + 69 * k` bytes
asks for a blob of about `k * s`. `protoToBlob` refuses a blob over zui's 1 GiB bound on a blob
(`Sui.maxBlob`, SUI-SPEC §5) before it allocates it. -/

open Sui

def putVarint (b0 : ByteArray) (v0 : Nat) : ByteArray := Id.run do
  let mut b := b0
  let mut v := v0
  while v >= 128 do
    b := b.push (v % 128 + 128).toUInt8
    v := v / 128
  return b.push v.toUInt8

def lenField (b : ByteArray) (num : Nat) (body : ByteArray) : ByteArray :=
  putVarint (putVarint b (num * 8 + 2)) body.size ++ body

/-- `{ 1: Bcs { 2: value } }`, the holder of one BCS value. -/
def holder (bcs : ByteArray) : ByteArray := lenField ByteArray.empty 1 (lenField ByteArray.empty 2 bcs)

def u64le (b0 : ByteArray) (v : Nat) : ByteArray := Id.run do
  let mut b := b0
  let mut x := v
  for _ in [0:8] do
    b := b.push (x % 256).toUInt8
    x := x / 256
  return b

def bytesOf (b0 : ByteArray) (x : UInt8) (n : Nat) : ByteArray := Id.run do
  let mut b := b0
  for _ in [0:n] do
    b := b.push x
  return b

def digest32 (b : ByteArray) : ByteArray := bytesOf (b.push 32) 7 32

/-- A proto whose one transaction's V2 effects list one object id as created `k` times, and whose
object set holds that object with `s` bytes of contents (BCS allows the repeated key): the blob
copies the object once per key, about `k * s` bytes from a proto of about `s + 69 * k`. -/
def amplified (s k : Nat) : ByteArray := Id.run do
  let lamport := 5
  let id := bytesOf ByteArray.empty 0xAB 32
  -- the object: Move, GasCoin, public transfer, version lamport, contents id ++ zeros
  let mut obj := ((ByteArray.empty.push 0).push 1).push 1
  obj := u64le obj lamport
  obj := putVarint obj (s + 32)
  obj := obj ++ id
  obj := bytesOf obj 0 s
  obj := digest32 (obj.push 3)
  obj := u64le obj 0
  -- effects V2: success, epoch 1, gas cost 0, a digest, no dependencies, lamport, k changes
  let mut e := (ByteArray.empty.push 1).push 0
  e := u64le e 1
  for _ in [0:4] do
    e := u64le e 0
  e := digest32 e
  e := ((e.push 0).push 0).push 0
  e := u64le e lamport
  e := putVarint e k
  for _ in [0:k] do
    e := e ++ id
    e := (e.push 0).push 1
    e := digest32 e
    e := (e.push 3).push 1
  e := (e.push 0).push 0
  -- contents V1, one transaction with no signatures
  let mut ct := (ByteArray.empty.push 0).push 1
  ct := digest32 (digest32 ct)
  ct := (ct.push 1).push 0
  let mut p := ByteArray.empty
  p := lenField p 3 (holder "summary".toUTF8)
  p := lenField p 4 (lenField ByteArray.empty 2 (bytesOf ByteArray.empty 0 48))
  p := lenField p 5 (holder ct)
  p := lenField p 6 (lenField (lenField ByteArray.empty 2 (holder "txdata".toUTF8)) 4 (holder e))
  p := lenField p 7 (lenField ByteArray.empty 1 (holder obj))
  return p

def main : IO Unit := do
  IO.println s!"the bound: {maxBlob} bytes"
  let small := amplified 1000 10
  let r10 := protoToBlob small
  IO.println s!"an object of 1000 bytes created 10 times ({small.size}-byte proto): {if r10.err == "" then s!"a {r10.blob.size}-byte blob" else r10.err}"
  let capped := protoToBlobUpTo small 10000
  IO.println s!"the same with blobs of at most 10000 bytes: {if capped.err == "" then s!"a {capped.blob.size}-byte blob" else capped.err}"
  let big := amplified 600000 2000
  let t3 ← IO.monoMsNow
  let rbig := protoToBlob big
  let t4 ← IO.monoMsNow
  IO.println s!"an object of 600000 bytes created 2000 times ({big.size}-byte proto): {if rbig.err == "" then s!"a {rbig.blob.size}-byte blob" else rbig.err}"
  IO.eprintln s!"amplified: {t4 - t3} ms"
