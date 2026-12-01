import Crypto.Blake2b
import Encoding.Hex

/-! BLAKE2b. The expected values come from Python's `hashlib.blake2b` and the BLAKE2 team's
`blake2-kat.json` (which agree):

* RFC 7693 appendix A (BLAKE2b-512 of "abc") and BLAKE2b-256 of "" and "abc";
* every message length from 0 to 300 bytes, at both 32 and 64 bytes of output, folded into one
  digest each (every padding case: empty, partial block, exactly one block, one byte over);
* every output length from 1 to 64;
* the keyed known answers (64-byte key, inputs of 0 to 255 bytes): six of them printed, all 256
  folded;
* Sui itself: the digest of a mainnet checkpoint summary, `BLAKE2b-256("CheckpointSummary::" ++
  bcs)`, must be the `previous_digest` the next checkpoint's summary carries, at the genesis
  checkpoint and in epoch 190. -/

def chainLink (summary next : String) : IO Unit := do
  let s := Hex.decode summary
  let n := Hex.decode next
  let d := Blake2b.digest "CheckpointSummary::" s
  -- the next summary: epoch, sequence number, transaction count (8 bytes each), the contents
  -- digest (a length byte and 32 bytes), then `previous_digest`: Some (1), length 32, the digest
  let prev := n.extract 59 91
  IO.println s!"{Hex.encode d} {n[57]! == 1 && n[58]! == 32 && d == prev}"

def main : IO Unit := do
  IO.println (Hex.encode (Blake2b.hash512 "abc".toUTF8))
  IO.println (Hex.encode (Blake2b.hash256 ByteArray.empty))
  IO.println (Hex.encode (Blake2b.hash256 "abc".toUTF8))
  -- lengths 0 to 300
  let mut msg := ByteArray.empty
  let mut acc256 := ByteArray.empty
  let mut acc512 := ByteArray.empty
  for i in [0:301] do
    acc256 := Blake2b.hash256 (acc256 ++ Blake2b.hash256 msg)
    acc512 := Blake2b.hash512 (acc512 ++ Blake2b.hash512 msg)
    msg := msg.push (i * 7 + 1).toUInt8
  IO.println (Hex.encode acc256)
  IO.println (Hex.encode acc512)
  -- output lengths 1 to 64
  let mut m := ByteArray.emptyWithCapacity 200
  for i in [0:200] do
    m := m.push (3 * i + 5).toUInt8
  let mut acc := ByteArray.empty
  for n in [1:65] do
    acc := Blake2b.hash512 (acc ++ Blake2b.hash n m)
  IO.println (Hex.encode acc)
  IO.println (Hex.encode (Blake2b.hash 20 m))
  -- keyed known answers
  let mut key := ByteArray.emptyWithCapacity 64
  for i in [0:64] do
    key := key.push i.toUInt8
  let mut input := ByteArray.empty
  let mut kat := ByteArray.empty
  for i in [0:256] do
    let out := Blake2b.hashKeyed 64 key input
    kat := Blake2b.hash512 (kat ++ out)
    if i == 0 || i == 1 || i == 127 || i == 128 || i == 129 || i == 255 then
      IO.println s!"{i} {Hex.encode out}"
    input := input.push i.toUInt8
  IO.println (Hex.encode kat)
  IO.println (Hex.encode (Blake2b.hashKeyed 32 "sui".toUTF8 "abc".toUTF8))
  -- mainnet checkpoint summaries: 0 → 1, and 16037028 → 16037029
  chainLink "00000000000000000000000000000000010000000000000020afd7a16eb2b1664026237e2476bec3e434af4c5385bcedba0b27b05714ecb70b00000000000000000000000000000000000000000000000000000000000000000080ea687687010000000000"
    "00000000000000000100000000000000020000000000000020c927263acd92a909ad94bb69578a40b5c5299c527e471e87608ab1efb972295c012035834a8ac17ca48fb14ac8f99c17c98747e95dd07294ae41a46b382246a4499b0000000000000000000000000000000000000000000000000000000000000000b648c77a87010000000000"
  chainLink "be00000000000000a4b4f400000000001816253100000000200f6693b0099800229730ff6dd701f018d64cff4d71d388b070271ca0f5bef3e201200c959eee2e900c09dd85d12b3f4a3fc905bccd0e7761aae22a04145ae4006eebe86b6ca92a02000060b0eb619b060000100b813975060000b04d01b3100000004a4dd44a8b010000000000"
    "be00000000000000a5b4f400000000001c1625310000000020cd191db52b9fe92e1eb381e939a1e185b76d93241fc1f67e710817dbc11ffa71012002805168d3a17059d9eabf1993953ad843e714585aa0c14a4eeb19d5db8ee19af8c08ea92a02000090ea38649b06000044ebc73b75060000ec3007b3100000002651d44a8b010000000000"
  -- the many-message interface gives each message's digest
  let many := Blake2b.hash256Many #[ByteArray.empty, "abc".toUTF8, m]
  IO.println s!"{many.size == 3 && many[0]! == Blake2b.hash256 ByteArray.empty && many[1]! == Blake2b.hash256 "abc".toUTF8 && many[2]! == Blake2b.hash256 m}"
  -- eight lanes (`Fast.blake2b8`: the AVX-512 routine on x86-64 with AVX-512, its definition elsewhere)
  -- over 41 messages of mixed lengths, block edges among them, against one message at a time
  let native := Fast.x86 && Fast.wide
  let mut big := ByteArray.emptyWithCapacity 5000
  for i in [0:5000] do
    big := big.push (i * 131 + i / 7).toUInt8
  let lens : Array Nat := #[0, 1, 127, 128, 129, 4097, 255, 256, 257, 3, 0, 1000, 64, 384, 385, 2, 129, 128, 511,
    512, 513, 4999, 7, 300, 300, 300, 870, 0, 1, 2, 3, 4, 5, 6, 127, 1023, 1024, 1025, 200, 2048, 33]
  let mut msgs : Array ByteArray := #[]
  for i in [0:lens.size] do
    msgs := msgs.push (big.extract i (i + lens[i]!))
  let lanes := Blake2b.hash256Lanes msgs native
  let mut agree := lanes.size == msgs.size
  let mut all := ByteArray.empty
  for i in [0:msgs.size] do
    if lanes[i]! != Blake2b.hash256 msgs[i]! then
      agree := false
    all := all ++ lanes[i]!
  IO.println s!"eight lanes, {msgs.size} messages: {Hex.encode (Blake2b.hash256 all)}, the same as one at a time: {agree}"
  let few := Blake2b.hash256Lanes #["abc".toUTF8, ByteArray.empty] native
  IO.println s!"two messages on eight lanes: {Hex.encode few[0]!} {Hex.encode few[1]!}"
  IO.println s!"and none: {(Blake2b.hash256Lanes #[] native).size}"
