import Crypto.Hmac
import Crypto.X25519
import Crypto.Poly1305
import Crypto.ChaChaPoly
import Crypto.AesGcm
import Encoding.Hex

/-! The primitives under TLS 1.3, against their published vectors: HMAC-SHA256 (RFC 4231),
HKDF-SHA256 (RFC 5869), X25519 (RFC 7748), ChaCha20, Poly1305 and their AEAD (RFC 8439), AES-128
(FIPS 197) and AES-128-GCM (the GCM specification's test cases 1 to 4). `tests/expected/tls_crypto.txt`
holds the documents' own outputs. Generated from the RFC text; RFC 7748's million-iteration case is
left out (minutes under the official interpreter). -/

/-- `b` with one bit of byte `i` flipped. -/
def flipBit (b : ByteArray) (i : Nat) : ByteArray := b.set! i (b[i]! ^^^ 1)

/-- RFC 7748 section 5.2: k = u = 9, then k, u := X25519(k, u), k. The results after 1 and 1000 steps. -/
def iterate : ByteArray × ByteArray := Id.run do
  let mut k := X25519.basePoint
  let mut u := X25519.basePoint
  let mut first := ByteArray.empty
  for i in [0:1000] do
    let next := X25519.x25519 k u
    u := k
    k := next
    if i == 0 then
      first := k
  return (first, k)

/-- The ChaCha20 stream one 64-byte block at a time (`ChaChaPoly.blockBytes`), whatever path
`xorStream` takes. -/
def streamByBlocks (key : Array UInt32) (counter : UInt32) (nonce data : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity data.size
  let mut off := 0
  let mut ctr := counter
  while off < data.size do
    let ks := ChaChaPoly.blockBytes key ctr nonce
    for i in [0:64] do
      if off + i < data.size then
        out := out.push (data[off + i]! ^^^ ks[i]!)
    off := off + 64
    ctr := ctr + 1
  return out

/-- Sixteen blocks side by side (`ChaChaPoly.blocks16`: vector instructions where `Fast.quick` holds)
against one at a time, on streams of many lengths, the 32-bit counter wrapping in one of them; and the
sixteen-lane path of `xorStream` on its own (`xorStreamWith`, from one whole block), under official Lean
too, at lengths either side of whole blocks and of the thresholds (`laneBlocks`: three and six
blocks). Under leanc without the vector instructions the sixteen-lane functions themselves are not
run (their operations would be instructions the processor lacks); `xorStream` then takes single
blocks. -/
def chachaLanes : String := Id.run do
  let key := ChaChaPoly.keyWords (Hex.decode "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
  let nonce := Hex.decode "000000090000004a00000000"
  let mut data := ByteArray.emptyWithCapacity 5000
  for i in [0:5000] do
    data := data.push (i * 29 + i / 3).toUInt8
  let mut agree := true
  let mut all := ByteArray.empty
  for n in #[0, 1, 64, 128, 129, 191, 192, 255, 383, 384, 385, 447, 448, 449, 511, 1023, 1024, 1025, 1100, 1471, 1472, 2048, 4999, 5000] do
    for ctr in #[1, 0xFFFFFFF8] do
      let piece := data.extract 0 n
      let x := ChaChaPoly.xorStream key ctr.toUInt32 nonce piece
      if x != streamByBlocks key ctr.toUInt32 nonce piece then
        agree := false
      all := all ++ x
  let mut lanes := true
  let mut alone := true
  if Fast.quick || !Fast.compiled then
    for n in #[64, 127, 128, 191, 192, 193, 383, 384, 385, 1023, 1024, 1088, 2111] do
      for ctr in #[7, 0xFFFFFFF3] do
        let piece := data.extract 3 (3 + n)
        if ChaChaPoly.xorStreamWith true 64 key ctr.toUInt32 nonce piece != streamByBlocks key ctr.toUInt32 nonce piece then
          alone := false
    let ks := ChaChaPoly.keystream16 (Fast.zeroed (64 * 64) (64 * 64)) key 0xFFFFFFF9 0x09000000 0x4a000000 0
    for j in [0:16] do
      if ks.extract (64 * (32 + j)) (64 * (33 + j)) != ChaChaPoly.blockBytes key (0xFFFFFFF9 + j.toUInt32) nonce then
        alone := false
    let f := ChaChaPoly.blocks16 key 0xFFFFFFF9 0x09000000 0x4a000000 0
    for j in [0:16] do
      let one := ChaChaPoly.blockBytes key (0xFFFFFFF9 + j.toUInt32) nonce
      for k in [0:16] do
        if Fast.le32 f (64 * k + 4 * j) != Fast.le32 one (4 * k) then
          lanes := false
  let d := Hmac.sha256 ByteArray.empty all
  let whole : Bool := ChaChaPoly.laneBlocks >= 3
  return s!"chacha20 sixteen blocks at a time: {Hex.encode (d.extract 0 16)}, the same as one at a time: {agree}, lanes: {lanes}, the sixteen-lane path on its own: {alone}, from whole blocks: {whole}"

def main : IO Unit := do
  IO.println s!"hmac1 {Hex.encode (Hmac.sha256 (Hex.decode "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b") (Hex.decode "4869205468657265"))}"
  IO.println s!"hmac2 {Hex.encode (Hmac.sha256 (Hex.decode "4a656665") (Hex.decode "7768617420646f2079612077616e7420666f72206e6f7468696e673f"))}"
  IO.println s!"hmac3 {Hex.encode (Hmac.sha256 (Hex.decode "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa") (Hex.decode "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd"))}"
  IO.println s!"hmac4 {Hex.encode (Hmac.sha256 (Hex.decode "0102030405060708090a0b0c0d0e0f10111213141516171819") (Hex.decode "cdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcd"))}"
  IO.println s!"hmac6 {Hex.encode (Hmac.sha256 (Hex.decode "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa") (Hex.decode "54657374205573696e67204c6172676572205468616e20426c6f636b2d53697a65204b6579202d2048617368204b6579204669727374"))}"
  IO.println s!"hmac7 {Hex.encode (Hmac.sha256 (Hex.decode "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa") (Hex.decode "5468697320697320612074657374207573696e672061206c6172676572207468616e20626c6f636b2d73697a65206b657920616e642061206c6172676572207468616e20626c6f636b2d73697a6520646174612e20546865206b6579206e6565647320746f20626520686173686564206265666f7265206265696e6720757365642062792074686520484d414320616c676f726974686d2e"))}"
  IO.println s!"hkdf1-prk {Hex.encode (Hkdf.extract (Hex.decode "000102030405060708090a0b0c") (Hex.decode "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"))}"
  IO.println s!"hkdf1-okm {Hex.encode (Hkdf.expand (Hkdf.extract (Hex.decode "000102030405060708090a0b0c") (Hex.decode "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b")) (Hex.decode "f0f1f2f3f4f5f6f7f8f9") 42)}"
  IO.println s!"hkdf2-prk {Hex.encode (Hkdf.extract (Hex.decode "606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeaf") (Hex.decode "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f"))}"
  IO.println s!"hkdf2-okm {Hex.encode (Hkdf.expand (Hkdf.extract (Hex.decode "606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeaf") (Hex.decode "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f")) (Hex.decode "b0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff") 82)}"
  IO.println s!"hkdf3-prk {Hex.encode (Hkdf.extract (Hex.decode "") (Hex.decode "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"))}"
  IO.println s!"hkdf3-okm {Hex.encode (Hkdf.expand (Hkdf.extract (Hex.decode "") (Hex.decode "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b")) (Hex.decode "") 42)}"
  IO.println s!"x25519-1 {Hex.encode (X25519.x25519 (Hex.decode "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4") (Hex.decode "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"))}"
  IO.println s!"x25519-2 {Hex.encode (X25519.x25519 (Hex.decode "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d") (Hex.decode "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"))}"
  let (k1, k1000) := iterate
  IO.println s!"x25519-iter1 {Hex.encode k1}"
  IO.println s!"x25519-iter1000 {Hex.encode k1000}"
  IO.println s!"x25519-alice-pub {Hex.encode (X25519.publicKey (Hex.decode "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"))}"
  IO.println s!"x25519-bob-pub {Hex.encode (X25519.publicKey (Hex.decode "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"))}"
  IO.println s!"x25519-shared-a {Hex.encode (X25519.x25519 (Hex.decode "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a") (Hex.decode "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"))}"
  IO.println s!"x25519-shared-b {Hex.encode (X25519.x25519 (Hex.decode "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb") (Hex.decode "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"))}"
  IO.println s!"chacha20-2.4.2 {Hex.encode (ChaChaPoly.xorStream (ChaChaPoly.keyWords (Hex.decode "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")) 1 (Hex.decode "000000000000004a00000000") (Hex.decode "4c616469657320616e642047656e746c656d656e206f662074686520636c617373206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73637265656e20776f756c642062652069742e"))}"
  IO.println s!"poly1305-2.5.2 {Hex.encode (Poly1305.mac (Hex.decode "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b") "Cryptographic Forum Research Group".toUTF8)}"
  IO.println s!"poly1305-A.3.1 {Hex.encode (Poly1305.mac (Hex.decode "0000000000000000000000000000000000000000000000000000000000000000") (Hex.decode "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"))}"
  IO.println s!"poly1305-A.3.2 {Hex.encode (Poly1305.mac (Hex.decode "0000000000000000000000000000000036e5f6b5c5e06070f0efca96227a863e") (Hex.decode "416e79207375626d697373696f6e20746f20746865204945544620696e74656e6465642062792074686520436f6e7472696275746f7220666f72207075626c69636174696f6e20617320616c6c206f722070617274206f6620616e204945544620496e7465726e65742d4472616674206f722052464320616e6420616e792073746174656d656e74206d6164652077697468696e2074686520636f6e74657874206f6620616e204945544620616374697669747920697320636f6e7369646572656420616e20224945544620436f6e747269627574696f6e222e20537563682073746174656d656e747320696e636c756465206f72616c2073746174656d656e747320696e20494554462073657373696f6e732c2061732077656c6c206173207772697474656e20616e6420656c656374726f6e696320636f6d6d756e69636174696f6e73206d61646520617420616e792074696d65206f7220706c6163652c207768696368206172652061646472657373656420746f"))}"
  IO.println s!"poly1305-A.3.3 {Hex.encode (Poly1305.mac (Hex.decode "36e5f6b5c5e06070f0efca96227a863e00000000000000000000000000000000") (Hex.decode "416e79207375626d697373696f6e20746f20746865204945544620696e74656e6465642062792074686520436f6e7472696275746f7220666f72207075626c69636174696f6e20617320616c6c206f722070617274206f6620616e204945544620496e7465726e65742d4472616674206f722052464320616e6420616e792073746174656d656e74206d6164652077697468696e2074686520636f6e74657874206f6620616e204945544620616374697669747920697320636f6e7369646572656420616e20224945544620436f6e747269627574696f6e222e20537563682073746174656d656e747320696e636c756465206f72616c2073746174656d656e747320696e20494554462073657373696f6e732c2061732077656c6c206173207772697474656e20616e6420656c656374726f6e696320636f6d6d756e69636174696f6e73206d61646520617420616e792074696d65206f7220706c6163652c207768696368206172652061646472657373656420746f"))}"
  IO.println s!"poly1305-A.3.4 {Hex.encode (Poly1305.mac (Hex.decode "1c9240a5eb55d38af333888604f6b5f0473917c1402b80099dca5cbc207075c0") (Hex.decode "2754776173206272696c6c69672c20616e642074686520736c6974687920746f7665730a446964206779726520616e642067696d626c6520696e2074686520776162653a0a416c6c206d696d737920776572652074686520626f726f676f7665732c0a416e6420746865206d6f6d65207261746873206f757467726162652e"))}"
  IO.println s!"poly1305-A.3.5 {Hex.encode (Poly1305.mac (Hex.decode "0200000000000000000000000000000000000000000000000000000000000000") (Hex.decode "ffffffffffffffffffffffffffffffff"))}"
  IO.println s!"poly1305-A.3.6 {Hex.encode (Poly1305.mac (Hex.decode "02000000000000000000000000000000ffffffffffffffffffffffffffffffff") (Hex.decode "02000000000000000000000000000000"))}"
  IO.println s!"poly1305-A.3.7 {Hex.encode (Poly1305.mac (Hex.decode "0100000000000000000000000000000000000000000000000000000000000000") (Hex.decode "fffffffffffffffffffffffffffffffff0ffffffffffffffffffffffffffffff11000000000000000000000000000000"))}"
  IO.println s!"poly1305-A.3.8 {Hex.encode (Poly1305.mac (Hex.decode "0100000000000000000000000000000000000000000000000000000000000000") (Hex.decode "fffffffffffffffffffffffffffffffffbfefefefefefefefefefefefefefefe01010101010101010101010101010101"))}"
  IO.println s!"poly1305-A.3.9 {Hex.encode (Poly1305.mac (Hex.decode "0200000000000000000000000000000000000000000000000000000000000000") (Hex.decode "fdffffffffffffffffffffffffffffff"))}"
  IO.println s!"poly1305-A.3.10 {Hex.encode (Poly1305.mac (Hex.decode "0100000000000000040000000000000000000000000000000000000000000000") (Hex.decode "e33594d7505e43b900000000000000003394d7505e4379cd01000000000000000000000000000000000000000000000001000000000000000000000000000000"))}"
  IO.println s!"poly1305-A.3.11 {Hex.encode (Poly1305.mac (Hex.decode "0100000000000000040000000000000000000000000000000000000000000000") (Hex.decode "e33594d7505e43b900000000000000003394d7505e4379cd010000000000000000000000000000000000000000000000"))}"
  IO.println s!"aead-2.8.2 {Hex.encode (ChaChaPoly.encrypt (Hex.decode "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f") (Hex.decode "070000004041424344454647") (Hex.decode "50515253c0c1c2c3c4c5c6c7") (Hex.decode "4c616469657320616e642047656e746c656d656e206f662074686520636c617373206f66202739393a204966204920636f756c64206f6666657220796f75206f6e6c79206f6e652074697020666f7220746865206675747572652c2073756e73637265656e20776f756c642062652069742e"))}"
  match ChaChaPoly.decrypt (Hex.decode "1c9240a5eb55d38af333888604f6b5f0473917c1402b80099dca5cbc207075c0") (Hex.decode "000000000102030405060708") (Hex.decode "f33388860000000000004e91") (Hex.decode "64a0861575861af460f062c79be643bd5e805cfd345cf389f108670ac76c8cb24c6cfc18755d43eea09ee94e382d26b0bdb7b73c321b0100d4f03b7f355894cf332f830e710b97ce98c8a84abd0b948114ad176e008d33bd60f982b1ff37c8559797a06ef4f0ef61c186324e2b3506383606907b6a7c02b0f9f6157b53c867e4b9166c767b804d46a59b5216cde7a4e99040c5a40433225ee282a1b0a06c523eaf4534d7f83fa1155b0047718cbc546a0d072b04b3564eea1b422273f548271a0bb2316053fa76991955ebd63159434ecebb4e466dae5a1073a6727627097a1049e617d91d361094fa68f0ff77987130305beaba2eda04df997b714d6c6f2c29a6ad5cb4022b02709beead9d67890cbb22392336fea1851f38") with
  | some pt => IO.println s!"aead-A.5 {Hex.encode pt}"
  | none => IO.println "aead-A.5 rejected"
  match ChaChaPoly.decrypt (Hex.decode "1c9240a5eb55d38af333888604f6b5f0473917c1402b80099dca5cbc207075c0") (Hex.decode "000000000102030405060708") (Hex.decode "f33388860000000000004e91") (flipBit (Hex.decode "64a0861575861af460f062c79be643bd5e805cfd345cf389f108670ac76c8cb24c6cfc18755d43eea09ee94e382d26b0bdb7b73c321b0100d4f03b7f355894cf332f830e710b97ce98c8a84abd0b948114ad176e008d33bd60f982b1ff37c8559797a06ef4f0ef61c186324e2b3506383606907b6a7c02b0f9f6157b53c867e4b9166c767b804d46a59b5216cde7a4e99040c5a40433225ee282a1b0a06c523eaf4534d7f83fa1155b0047718cbc546a0d072b04b3564eea1b422273f548271a0bb2316053fa76991955ebd63159434ecebb4e466dae5a1073a6727627097a1049e617d91d361094fa68f0ff77987130305beaba2eda04df997b714d6c6f2c29a6ad5cb4022b02709beead9d67890cbb22392336fea1851f38") 7) with
  | some _ => IO.println "aead-A.5-tampered accepted"
  | none => IO.println "aead-A.5-tampered rejected"
  IO.println s!"aes128-fips197-C.1 {Hex.encode (AesGcm.encryptOne (Hex.decode "000102030405060708090a0b0c0d0e0f") (Hex.decode "00112233445566778899aabbccddeeff"))}"
  IO.println s!"gcm-1 {Hex.encode (AesGcm.encrypt (AesGcm.Key.init (Hex.decode "00000000000000000000000000000000")) (Hex.decode "000000000000000000000000") (Hex.decode "") (Hex.decode ""))}"
  IO.println s!"gcm-2 {Hex.encode (AesGcm.encrypt (AesGcm.Key.init (Hex.decode "00000000000000000000000000000000")) (Hex.decode "000000000000000000000000") (Hex.decode "") (Hex.decode "00000000000000000000000000000000"))}"
  IO.println s!"gcm-3 {Hex.encode (AesGcm.encrypt (AesGcm.Key.init (Hex.decode "feffe9928665731c6d6a8f9467308308")) (Hex.decode "cafebabefacedbaddecaf888") (Hex.decode "") (Hex.decode "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255"))}"
  IO.println s!"gcm-4 {Hex.encode (AesGcm.encrypt (AesGcm.Key.init (Hex.decode "feffe9928665731c6d6a8f9467308308")) (Hex.decode "cafebabefacedbaddecaf888") (Hex.decode "feedfacedeadbeeffeedfacedeadbeefabaddad2") (Hex.decode "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39"))}"
  match AesGcm.decrypt (AesGcm.Key.init (Hex.decode "feffe9928665731c6d6a8f9467308308")) (Hex.decode "cafebabefacedbaddecaf888") (Hex.decode "feedfacedeadbeeffeedfacedeadbeefabaddad2") (Hex.decode "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47") with
  | some pt => IO.println s!"gcm-4-open {Hex.encode pt}"
  | none => IO.println "gcm-4-open rejected"
  match AesGcm.decrypt (AesGcm.Key.init (Hex.decode "feffe9928665731c6d6a8f9467308308")) (Hex.decode "cafebabefacedbaddecaf888") (Hex.decode "feedfacedeadbeeffeedfacedeadbeefabaddad2") (flipBit (Hex.decode "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47") 70) with
  | some _ => IO.println "gcm-4-tampered accepted"
  | none => IO.println "gcm-4-tampered rejected"
  IO.println chachaLanes
