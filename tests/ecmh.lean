import Crypto.Ecmh
import Encoding.Hex

/-! Ristretto255 and Sui ECMH unit & known-vector tests. -/

def main : IO Unit := do
  -- 1. Empty accumulator
  let e0 := Ecmh.empty
  IO.println s!"empty acc:    {Hex.encode (Ecmh.toBytes e0)}"
  IO.println s!"empty digest: {Hex.encode (Ecmh.digest e0)}"

  -- 2. Base point / generator encoding (RFC 9496 Section 4.4)
  let genEnc := Ecmh.Ristretto.encode Ecmh.Ristretto.generator
  IO.println s!"generator:    {Hex.encode genEnc}"
  let genBack := Ecmh.Ristretto.decode genEnc
  let genOk := match genBack with
    | some r => Ecmh.Ristretto.eq r Ecmh.Ristretto.generator && Ecmh.Ristretto.encode r == genEnc
    | none => false
  IO.println s!"gen decode:   {genOk}"

  -- 3. Known fastcrypto ECMH vectors (from zui-corpus vectors/ecmh/vectors.jsonl)
  let v0 := Ecmh.insert Ecmh.empty (Hex.decode "70748d1b689d684ee49a94c29fd17e4a51d645afa17a0403f4ebcfd9998ce3c413280779bf92c62aa722a4c0c4be2bd87a0aa8ec862e")
  IO.println s!"one/0 acc:    {Hex.encode (Ecmh.toBytes v0)}"
  IO.println s!"one/0 digest: {Hex.encode (Ecmh.digest v0)}"

  let v1 := Ecmh.insert Ecmh.empty ByteArray.empty
  IO.println s!"one/1 acc:    {Hex.encode (Ecmh.toBytes v1)}"
  IO.println s!"one/1 digest: {Hex.encode (Ecmh.digest v1)}"

  let v3 := Ecmh.insert Ecmh.empty (Hex.decode "6fafcc69df5198290490275616a88eeaedf7830ab23a3c42697e1c9be321a326")
  IO.println s!"one/3 acc:    {Hex.encode (Ecmh.toBytes v3)}"
  IO.println s!"one/3 digest: {Hex.encode (Ecmh.digest v3)}"

  -- 4. Commutativity, associativity, union, insertAll, and removal cancellation
  let items : Array ByteArray := #[
    "alpha".toUTF8,
    "beta".toUTF8,
    ByteArray.empty,
    "sui-ecmh-test-item".toUTF8,
    Hex.decode "deadbeef01020304"
  ]
  let mut a := Ecmh.empty
  for i in [0:items.size] do
    a := Ecmh.insert a items[i]!
  let mut b := Ecmh.empty
  for i in [0:items.size] do
    b := Ecmh.insert b items[items.size - 1 - i]!
  let c := Ecmh.insertAll Ecmh.empty items
  let u1 := Ecmh.insert (Ecmh.insert Ecmh.empty items[0]!) items[1]!
  let u2 := Ecmh.insert (Ecmh.insert (Ecmh.insert Ecmh.empty items[2]!) items[3]!) items[4]!
  let u := Ecmh.union u1 u2
  IO.println s!"order indep:  {Ecmh.toBytes a == Ecmh.toBytes b} {Ecmh.digest a == Ecmh.digest b}"
  IO.println s!"insertAll:    {Ecmh.toBytes a == Ecmh.toBytes c}"
  IO.println s!"union:        {Ecmh.toBytes a == Ecmh.toBytes u}"

  -- Remove all items back to identity
  let mut r := a
  for i in [0:items.size] do
    r := Ecmh.remove r items[i]!
  IO.println s!"remove->zero: {Ecmh.toBytes r == Ecmh.toBytes Ecmh.empty} {Ecmh.Ristretto.isIdentity r.acc}"

  -- 5. Roundtrip fromBytes / toBytes and known invalid encodings
  let knownHex := "a0e00501ee6ab000d16bbe6792d0ee4b636f1f833de94c722ac8907422c3d101"
  let knownOk := match Ecmh.fromBytes (Hex.decode knownHex) with
    | some acc => Hex.encode (Ecmh.toBytes acc) == knownHex &&
                  Hex.encode (Ecmh.digest acc) == "948a9a0e60b7752308740299e0b291c42e8dfeba684fd4788d899eb6174d9ded"
    | none => false
  IO.println s!"known acc:    {knownOk}"

  -- Reject wrong length, non-canonical (>= p), odd (negative), and non-Ristretto bytes
  let badLen := (Ecmh.fromBytes (Hex.decode "0000")).isNone
  let badOdd := (Ecmh.fromBytes (Hex.decode "0100000000000000000000000000000000000000000000000000000000000000")).isNone
  let badTop := (Ecmh.fromBytes (Hex.decode "0000000000000000000000000000000000000000000000000000000000000080")).isNone
  let badGeP := (Ecmh.fromBytes (Hex.decode "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f")).isNone
  let badNotPt := (Ecmh.fromBytes (Hex.decode "0200000000000000000000000000000000000000000000000000000000000000")).isNone
  let badNotPt2 := (Ecmh.fromBytes (Hex.decode "26943137645e27792074048e814a44a2078073647025216f32467c7261790d6e")).isNone
  IO.println s!"rejections:   {badLen} {badOdd} {badTop} {badGeP} {badNotPt} {badNotPt2}"
