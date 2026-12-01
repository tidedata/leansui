import Fast
import Encoding.Bcs
import Encoding.JwtJson
import Encoding.JwtBase64
import Crypto.Ecdsa
import Crypto.Blake2b
import Crypto.Sha256

/-!
# Passkey (WebAuthn) authenticators

Sui's flag-6 signatures, `PasskeyAuthenticator` (sui-types mainnet-v1.83.1), ported from zui
`src/crypto/sig/user.zig` and `src/crypto/sig/json.zig`:

- the BCS `RawPasskeyAuthenticator { authenticator_data: Vec<u8>, client_data_json: String,
  user_signature: Vec<u8> }`, then its `TryFrom` checks: the user signature is a well-formed
  `Signature` (flag and exact length) of scheme secp256r1; the client data is
  `serde_json::from_str::<CollectedClientData>` (passkey-types 0.4.0) with type `webauthn.get`;
  its challenge decodes (base64url, unpadded, canonical) to exactly 32 bytes; the key parses and
  1 <= r, s < n;
- `verify_claims`: the author is the passkey address, the challenge is the intent message
  digest, and the P-256 signature verifies over the message authenticator_data ||
  SHA-256(client_data_json), which the key hashes with SHA-256.

`clientData` follows serde_json 1.0.145 without `arbitrary_precision` or `float_roundtrip`: one
object, fields matched after unescaping ("type": a string or `{"<variant>": null}`; "challenge"
and "origin": strings; "crossOrigin": null or a bool; each at most once; the first three
required), any other key with any JSON value (fully parsed: strings, escapes and numbers are
checked, a number whose f64 is infinite is an error), nesting limited to 127 levels.
-/

namespace Passkey

def isDigit (c : UInt8) : Bool := c >= 48 && c <= 57

/-- 10^e correctly rounded to an f64, as mantissa (53 bits) and binary exponent plus 64, for e in
0..308: serde_json's `POW10` table. -/
def pow10Mantissa : Array UInt64 := #[
  4503599627370496, 5629499534213120, 7036874417766400, 8796093022208000, 5497558138880000, 6871947673600000,
  8589934592000000, 5368709120000000, 6710886400000000, 8388608000000000, 5242880000000000, 6553600000000000,
  8192000000000000, 5120000000000000, 6400000000000000, 8000000000000000, 5000000000000000, 6250000000000000,
  7812500000000000, 4882812500000000, 6103515625000000, 7629394531250000, 4768371582031250, 5960464477539062,
  7450580596923828, 4656612873077393, 5820766091346741, 7275957614183426, 4547473508864641, 5684341886080801,
  7105427357601002, 8881784197001252, 5551115123125783, 6938893903907228, 8673617379884035, 5421010862427522,
  6776263578034403, 8470329472543003, 5293955920339377, 6617444900424221, 8271806125530277, 5169878828456423,
  6462348535570529, 8077935669463161, 5048709793414476, 6310887241768094, 7888609052210118, 4930380657631324,
  6162975822039155, 7703719777548943, 4814824860968090, 6018531076210112, 7523163845262640, 4701977403289150,
  5877471754111438, 7346839692639297, 4591774807899561, 5739718509874451, 7174648137343063, 8968310171678829,
  5605193857299268, 7006492321624085, 8758115402030107, 5473822126268817, 6842277657836021, 8552847072295026,
  5345529420184391, 6681911775230489, 8352389719038111, 5220243574398820, 6525304467998525, 8156630584998156,
  5097894115623847, 6372367644529809, 7965459555662261, 4978412222288913, 6223015277861142, 7778769097326427,
  4861730685829017, 6077163357286271, 7596454196607839, 4747783872879899, 5934729841099874, 7418412301374843,
  4636507688359277, 5795634610449096, 7244543263061370, 4527839539413356, 5659799424266695, 7074749280333369,
  8843436600416711, 5527147875260445, 6908934844075556, 8636168555094445, 5397605346934028, 6747006683667535,
  8433758354584419, 5271098971615262, 6588873714519077, 8236092143148846, 5147557589468029, 6434446986835036,
  8043058733543795, 5026911708464872, 6283639635581090, 7854549544476362, 4909093465297727, 6136366831622158,
  7670458539527698, 4794036587204811, 5992545734006014, 7490682167507517, 4681676354692198, 5852095443365248,
  7315119304206560, 4571949565129100, 5714936956411375, 7143671195514219, 8929588994392773, 5580993121495483,
  6976241401869354, 8720301752336693, 5450188595210433, 6812735744013041, 8515919680016301, 5322449800010188,
  6653062250012735, 8316327812515919, 5197704882822450, 6497131103528062, 8121413879410078, 5075883674631298,
  6344854593289123, 7931068241611404, 4956917651007127, 6196147063758909, 7745183829698637, 4840739893561648,
  6050924866952060, 7563656083690075, 4727285052306297, 5909106315382871, 7386382894228589, 4616489308892868,
  5770611636116085, 7213264545145106, 4508290340715691, 5635362925894614, 7044203657368268, 8805254571710335,
  5503284107318959, 6879105134148699, 8598881417685874, 5374300886053671, 6717876107567089, 8397345134458861,
  5248340709036788, 6560425886295985, 8200532357869981, 5125332723668738, 6406665904585923, 8008332380732404,
  5005207737957752, 6256509672447190, 7820637090558988, 4887898181599367, 6109872726999209, 7637340908749012,
  4773338067968132, 5966672584960165, 7458340731200207, 4661462957000129, 5826828696250162, 7283535870312702,
  4552209918945439, 5690262398681798, 7112827998352248, 8891034997940310, 5556896873712694, 6946121092140867,
  8682651365176084, 5426657103235052, 6783321379043816, 8479151723804769, 5299469827377981, 6624337284222476,
  8280421605278095, 5175263503298809, 6469079379123512, 8086349223904390, 5053968264940244, 6317460331175305,
  7896825413969131, 4935515883730707, 6169394854663383, 7711743568329229, 4819839730205768, 6024799662757210,
  7530999578446513, 4706874736529071, 5883593420661338, 7354491775826673, 4596557359891670, 5745696699864588,
  7182120874830735, 8977651093538419, 5611031933461512, 7013789916826890, 8767237396033612, 5479523372521008,
  6849404215651259, 8561755269564074, 5351097043477546, 6688871304346933, 8361089130433666, 5225680706521041,
  6532100883151302, 8165126103939127, 5103203814961955, 6379004768702443, 7973755960878054, 4983597475548784,
  6229496844435980, 7786871055544975, 4866794409715609, 6083493012144511, 7604366265180639, 4752728915737900,
  5940911144672374, 7426138930840468, 4641336831775293, 5801671039719116, 7252088799648895, 4532555499780559,
  5665694374725699, 7082117968407124, 8852647460508905, 5532904662818065, 6916130828522582, 8645163535653227,
  5403227209783267, 6754034012229084, 8442542515286355, 5276589072053972, 6595736340067465, 8244670425084331,
  5152919015677707, 6441148769597133, 8051435961996417, 5032147476247760, 6290184345309700, 7862730431637126,
  4914206519773204, 6142758149716504, 7678447687145630, 4799029804466019, 5998787255582524, 7498484069478155,
  4686552543423847, 5858190679279808, 7322738349099761, 4576711468187350, 5720889335234188, 7151111669042735,
  8938889586303419, 5586805991439637, 6983507489299546, 8729384361624432, 5455865226015270, 6819831532519088,
  8524789415648860, 5327993384780537, 6659991730975672, 8324989663719589, 5203118539824743, 6503898174780929,
  8129872718476162, 5081170449047601, 6351463061309501, 7939328826636877, 4962080516648048, 6202600645810060,
  7753250807262575, 4845781754539109, 6057227193173887, 7571533991467358, 4732208744667099, 5915260930833874,
  7394076163542342, 4621297602213964, 5776622002767455, 7220777503459318, 4512985939662074, 5641232424577592,
  7051540530721991, 8814425663402488, 5509016039626555, 6886270049533194, 8607837561916492, 5379898476197808,
  6724873095247260, 8406091369059075, 5253807105661922, 6567258882077402, 8209073602596752, 5130671001622970,
  6413338752028713, 8016673440035891, 5010420900022432]

def pow10Exp : Array Nat := #[
  12, 15, 18, 21, 25, 28, 31, 35, 38, 41, 45, 48, 51, 55, 58, 61, 65, 68, 71, 75,
  78, 81, 85, 88, 91, 95, 98, 101, 105, 108, 111, 114, 118, 121, 124, 128, 131, 134, 138, 141,
  144, 148, 151, 154, 158, 161, 164, 168, 171, 174, 178, 181, 184, 188, 191, 194, 198, 201, 204, 207,
  211, 214, 217, 221, 224, 227, 231, 234, 237, 241, 244, 247, 251, 254, 257, 261, 264, 267, 271, 274,
  277, 281, 284, 287, 291, 294, 297, 301, 304, 307, 310, 314, 317, 320, 324, 327, 330, 334, 337, 340,
  344, 347, 350, 354, 357, 360, 364, 367, 370, 374, 377, 380, 384, 387, 390, 394, 397, 400, 403, 407,
  410, 413, 417, 420, 423, 427, 430, 433, 437, 440, 443, 447, 450, 453, 457, 460, 463, 467, 470, 473,
  477, 480, 483, 487, 490, 493, 497, 500, 503, 506, 510, 513, 516, 520, 523, 526, 530, 533, 536, 540,
  543, 546, 550, 553, 556, 560, 563, 566, 570, 573, 576, 580, 583, 586, 590, 593, 596, 599, 603, 606,
  609, 613, 616, 619, 623, 626, 629, 633, 636, 639, 643, 646, 649, 653, 656, 659, 663, 666, 669, 673,
  676, 679, 683, 686, 689, 692, 696, 699, 702, 706, 709, 712, 716, 719, 722, 726, 729, 732, 736, 739,
  742, 746, 749, 752, 756, 759, 762, 766, 769, 772, 776, 779, 782, 786, 789, 792, 795, 799, 802, 805,
  809, 812, 815, 819, 822, 825, 829, 832, 835, 839, 842, 845, 849, 852, 855, 859, 862, 865, 869, 872,
  875, 879, 882, 885, 888, 892, 895, 898, 902, 905, 908, 912, 915, 918, 922, 925, 928, 932, 935, 938,
  942, 945, 948, 952, 955, 958, 962, 965, 968, 972, 975, 978, 982, 985, 988, 991, 995, 998, 1001, 1005,
  1008, 1011, 1015, 1018, 1021, 1025, 1028, 1031, 1035]

/-- Bit length of a 64-bit word. -/
def bitLen64 (x : UInt64) : Nat := Id.run do
  let mut n := 0
  let mut v := x
  while v != 0 do
    v := v >>> 1
    n := n + 1
  return n

/-- serde_json `f64_from_parts(sig, exp)` for `exp >= 0`: is `RN(RN(sig) × RN(10^exp))` infinite?
Exact integer arithmetic on the binary values: `RN(sig) = m1·2^a1`, `RN(10^exp) = m2·2^a2`, and
the product overflows when it reaches 2^1024 − 2^970 (where round-half-even goes to infinity). -/
def overflowsParts (sig : UInt64) (e : Nat) : Bool := Id.run do
  if sig == 0 then
    return false
  if e >= 309 then
    return true
  -- RN(sig): 53 significant bits, ties to even
  let bl := bitLen64 sig
  let mut m1 := sig
  let mut a1 := 0
  if bl > 53 then
    let k := bl - 53
    let rem := sig &&& ((1 <<< k.toUInt64) - 1)
    let half : UInt64 := 1 <<< (k - 1).toUInt64
    m1 := sig >>> k.toUInt64
    a1 := k
    if rem > half || (rem == half && m1 &&& 1 == 1) then
      m1 := m1 + 1
      if m1 == (0x20000000000000 : UInt64) then
        m1 := (0x10000000000000 : UInt64)
        a1 := a1 + 1
  let m2 := pow10Mantissa[e]!
  let a2 := pow10Exp[e]!
  -- M = m1·m2, 128 bits
  let lo := m1 * m2
  let hi := Fast.mulHi m1 m2
  let blM := if hi != 0 then 64 + bitLen64 hi else bitLen64 lo
  -- the value is M·2^(a1 + a2 − 64); its top bit is at bl(M) + a1 + a2 − 64 − 1
  let top := blM + a1 + a2
  if top >= 1025 + 64 then
    return true
  if top < 1024 + 64 then
    return false
  -- bl(M) + E = 1024: compare M with (2^54 − 1)·2^(bl(M) − 54)
  if blM < 54 then
    return false
  let sh := blM - 54
  let shifted := if sh == 0 then lo else (lo >>> sh.toUInt64) ||| (hi <<< (64 - sh).toUInt64)
  return shifted >= (0x3FFFFFFFFFFFFF : UInt64)

/-- A JSON number from `i0` (serde_json `parse_number` into `Content`): 0 on failure, else the
position after it plus one. -/
def number (s : ByteArray) (i0 : Nat) : Nat := Id.run do
  let mut i := i0
  if i < s.size && s[i]! == 45 then
    i := i + 1
  if i >= s.size then
    return 0
  let first := s[i]!
  i := i + 1
  let limit : UInt64 := 0xFFFFFFFFFFFFFFFF
  let mut sig : UInt64 := 0
  -- the decimal exponent so far, as a value plus 2^32 (an i32 kept in range by saturation)
  let off : Nat := 4294967296
  let mut exp := off
  -- 0: plain integer, done; 1: '.' follows; 2: 'e' follows; 3: from parts
  let mut next := 0
  if first == 48 then
    if i < s.size && isDigit s[i]! then
      return 0
  else if isDigit first then
    sig := (first - 48).toUInt64
    let mut long := false
    while i < s.size && isDigit s[i]! do
      let d := (s[i]! - 48).toUInt64
      if !long && sig >= limit / 10 && (sig > limit / 10 || d > limit % 10) then
        long := true
      if long then
        exp := exp + 1
      else
        sig := sig * 10 + d
      i := i + 1
    if long then
      next := 3
  else
    return 0
  if i < s.size && s[i]! == 46 then
    -- fraction
    i := i + 1
    let mut after := 0
    let mut overflowed := false
    while i < s.size && isDigit s[i]! do
      let d := (s[i]! - 48).toUInt64
      if !overflowed && sig >= limit / 10 && (sig > limit / 10 || d > limit % 10) then
        overflowed := true
      if !overflowed then
        sig := sig * 10 + d
        after := after + 1
      i := i + 1
    if !overflowed && after == 0 then
      return 0
    exp := exp - after
    next := 3
  if i < s.size && (s[i]! == 101 || s[i]! == 69) then
    i := i + 1
    let mut positive := true
    if i < s.size && (s[i]! == 43 || s[i]! == 45) then
      positive := s[i]! == 43
      i := i + 1
    if i >= s.size || !(isDigit s[i]!) then
      return 0
    let mut e : Nat := (s[i]! - 48).toNat
    i := i + 1
    let maxI32 : Nat := 2147483647
    let mut big := false
    while i < s.size && isDigit s[i]! do
      let d := (s[i]! - 48).toNat
      i := i + 1
      if !big && e >= maxI32 / 10 && (e > maxI32 / 10 || d > maxI32 % 10) then
        if sig != 0 && positive then
          return 0
        big := true
      if !big then
        e := e * 10 + d
    if big then
      return i + 1
    if positive then
      exp := if exp + e > off + maxI32 then off + maxI32 else exp + e
    else
      exp := if exp < e + off - (maxI32 + 1) then off - (maxI32 + 1) else exp - e
    next := 3
  if next == 3 && exp >= off && overflowsParts sig (exp - off) then
    return 0
  return i + 1

/-- A string from its opening quote; `keep`: write the unescaped bytes. Returns the position
after it plus one (0 on failure) and the bytes. -/
def str (s : ByteArray) (i0 : Nat) (keep : Bool) : Nat × ByteArray := Id.run do
  let mut i := i0 + 1
  let mut out := ByteArray.empty
  while true do
    if i >= s.size then
      return (0, out)
    let c := s[i]!
    i := i + 1
    if c == 34 then
      break
    if c == 92 then
      if i >= s.size then
        return (0, out)
      let e := s[i]!
      i := i + 1
      let mut cp : Nat := 0
      if e == 34 || e == 92 || e == 47 then
        cp := e.toNat
      else if e == 98 then
        cp := 8
      else if e == 102 then
        cp := 12
      else if e == 110 then
        cp := 10
      else if e == 114 then
        cp := 13
      else if e == 116 then
        cp := 9
      else if e == 117 then
        let n1 := JwtJson.hex4 s i
        if n1 == 65536 then
          return (0, out)
        i := i + 4
        if n1 >= 0xDC00 && n1 <= 0xDFFF then
          return (0, out)
        if n1 >= 0xD800 && n1 <= 0xDBFF then
          if i >= s.size || s[i]! != 92 then
            return (0, out)
          i := i + 1
          if i >= s.size || s[i]! != 117 then
            return (0, out)
          i := i + 1
          let n2 := JwtJson.hex4 s i
          if n2 == 65536 then
            return (0, out)
          i := i + 4
          if n2 < 0xDC00 || n2 > 0xDFFF then
            return (0, out)
          cp := 0x10000 + (n1 - 0xD800) * 1024 + (n2 - 0xDC00)
        else
          cp := n1
      else
        return (0, out)
      if keep then
        out := JwtJson.pushCp out cp
    else
      if c < 32 then
        return (0, out)
      if keep then
        out := out.push c
  return (i + 1, out)

def wsAt (s : ByteArray) (i : Nat) : Nat := JwtJson.ws s i

/-- Any JSON value (serde_json `deserialize_any` into `Content`); `depth`: serde_json's
remaining depth. The position after it plus one, or 0. -/
partial def value (s : ByteArray) (i0 : Nat) (depth : Nat) : Nat := Id.run do
  let i := wsAt s i0
  if i >= s.size then
    return 0
  let c := s[i]!
  if c == 110 then
    return JwtJson.ident s i "null"
  if c == 116 then
    return JwtJson.ident s i "true"
  if c == 102 then
    return JwtJson.ident s i "false"
  if c == 34 then
    return (str s i false).1
  if c == 45 || isDigit c then
    return number s i
  if c == 91 then
    if depth <= 1 then
      return 0
    let mut j := wsAt s (i + 1)
    if j < s.size && s[j]! == 93 then
      return j + 2
    while true do
      let r := value s j (depth - 1)
      if r == 0 then
        return 0
      j := wsAt s (r - 1)
      if j >= s.size then
        return 0
      let d := s[j]!
      j := j + 1
      if d == 93 then
        return j + 1
      if d != 44 then
        return 0
      j := wsAt s j
      if j < s.size && s[j]! == 93 then
        return 0
    return 0
  if c == 123 then
    if depth <= 1 then
      return 0
    let mut j := i + 1
    let mut first := true
    while true do
      j := wsAt s j
      if j >= s.size then
        return 0
      let d := s[j]!
      if d == 125 then
        return j + 2
      if !first then
        if d != 44 then
          return 0
        j := wsAt s (j + 1)
        if j >= s.size || s[j]! != 34 then
          return 0
      else if d != 34 then
        return 0
      first := false
      let k := (str s j false).1
      if k == 0 then
        return 0
      j := wsAt s (k - 1)
      if j >= s.size || s[j]! != 58 then
        return 0
      let r := value s (j + 1) (depth - 1)
      if r == 0 then
        return 0
      j := r - 1
    return 0
  return 0

/-- A `ClientDataType` variant name: 0 create, 1 get, 2 payment.get, 3 not one. -/
def variantOf (name : ByteArray) : Nat :=
  if name == "webauthn.create".toUTF8 then 0
  else if name == "webauthn.get".toUTF8 then 1
  else if name == "payment.get".toUTF8 then 2
  else 3

/-- What `clientData` returns: whether it parsed, the type (see `variantOf`), and the challenge
string as unescaped. -/
structure ClientData where
  ok : Bool
  ty : Nat
  challenge : ByteArray
  deriving Inhabited

def bad : ClientData := ⟨false, 3, ByteArray.empty⟩

/-- `serde_json::from_str::<CollectedClientData>`. -/
def clientData (s : ByteArray) : ClientData := Id.run do
  let mut i := wsAt s 0
  if i >= s.size || s[i]! != 123 then
    return bad
  -- the top object takes one level of the 128
  let depth := 127
  i := i + 1
  let mut ty := 4
  let mut challenge : Option ByteArray := none
  let mut haveOrigin := false
  let mut haveCross := false
  let mut first := true
  while true do
    i := wsAt s i
    if i >= s.size then
      return bad
    let d := s[i]!
    if d == 125 then
      i := i + 1
      break
    if !first then
      if d != 44 then
        return bad
      i := wsAt s (i + 1)
      if i >= s.size || s[i]! != 34 then
        return bad
    else if d != 34 then
      return bad
    first := false
    let (kEnd, key) := str s i true
    if kEnd == 0 then
      return bad
    i := wsAt s (kEnd - 1)
    if i >= s.size || s[i]! != 58 then
      return bad
    i := wsAt s (i + 1)
    if key == "type".toUTF8 then
      if ty != 4 then
        return bad
      if i >= s.size then
        return bad
      if s[i]! == 34 then
        let (e, name) := str s i true
        if e == 0 || name.size > 16 then
          return bad
        ty := variantOf name
        if ty == 3 then
          return bad
        i := e - 1
      else if s[i]! == 123 then
        if depth <= 1 then
          return bad
        i := wsAt s (i + 1)
        if i >= s.size || s[i]! != 34 then
          return bad
        let (e, name) := str s i true
        if e == 0 || name.size > 16 then
          return bad
        ty := variantOf name
        if ty == 3 then
          return bad
        i := wsAt s (e - 1)
        if i >= s.size || s[i]! != 58 then
          return bad
        i := wsAt s (i + 1)
        if i >= s.size || s[i]! != 110 then
          return bad
        let r := JwtJson.ident s i "null"
        if r == 0 then
          return bad
        i := wsAt s (r - 1)
        if i >= s.size || s[i]! != 125 then
          return bad
        i := i + 1
      else
        return bad
    else if key == "challenge".toUTF8 then
      if challenge.isSome || i >= s.size || s[i]! != 34 then
        return bad
      let (e, c) := str s i true
      if e == 0 then
        return bad
      challenge := some c
      i := e - 1
    else if key == "origin".toUTF8 then
      if haveOrigin || i >= s.size || s[i]! != 34 then
        return bad
      let e := (str s i false).1
      if e == 0 then
        return bad
      haveOrigin := true
      i := e - 1
    else if key == "crossOrigin".toUTF8 then
      if haveCross || i >= s.size then
        return bad
      let c := s[i]!
      let r := if c == 110 then JwtJson.ident s i "null" else if c == 116 then JwtJson.ident s i "true"
        else if c == 102 then JwtJson.ident s i "false" else 0
      if r == 0 then
        return bad
      haveCross := true
      i := r - 1
    else
      let r := value s i depth
      if r == 0 then
        return bad
      i := r - 1
  if wsAt s i != s.size then
    return bad
  if ty == 4 || !haveOrigin then
    return bad
  match challenge with
  | none => return bad
  | some c => return ⟨true, ty, c⟩

/-- A parsed `PasskeyAuthenticator`. -/
structure Authenticator where
  authenticatorData : ByteArray
  clientDataJson : ByteArray
  /-- r || s, 64 bytes -/
  sig : ByteArray
  /-- the compressed (or compact) secp256r1 key as given, 33 bytes -/
  pk : ByteArray
  challenge : ByteArray
  deriving Inhabited

/-- The `Signature::from_bytes` length of a user signature by its flag (0: not a scheme). -/
def sigLen (flag : UInt8) : Nat :=
  if flag == 0 then 97 else if flag == 1 || flag == 2 then 98 else if flag == 7 then 1 + 3309 + 1952 else 0

/-- `PasskeyAuthenticator::from_bytes` of the payload `b[o, o + n)` (after the 0x06 flag). -/
def parse (b : ByteArray) (o n : Nat) : Option Authenticator := Id.run do
  let stop := o + n
  let c0 := Bcs.start o
  let l1 := Bcs.length b c0
  let c1 := Bcs.take b l1.cur l1.val
  if c1.err != 0 || c1.pos > stop then
    return none
  let ad := b.extract l1.cur.pos c1.pos
  let l2 := Bcs.length b c1
  let c2 := Bcs.take b l2.cur l2.val
  if c2.err != 0 || c2.pos > stop then
    return none
  if !(Bcs.utf8Valid b l2.cur.pos c2.pos) then
    return none
  let cdj := b.extract l2.cur.pos c2.pos
  let l3 := Bcs.length b c2
  let c3 := Bcs.take b l3.cur l3.val
  if c3.err != 0 || c3.pos != stop then
    return none
  let us := b.extract l3.cur.pos c3.pos
  if us.size == 0 || sigLen us[0]! == 0 || us.size != sigLen us[0]! then
    return none
  let cd := clientData cdj
  if !cd.ok || cd.ty != 1 then
    return none
  if cd.challenge.size > 64 then
    return none
  match JwtBase64.decodeAll cd.challenge true with
  | none => return none
  | some ch =>
    if ch.size != 32 then
      return none
    if us[0]! != 2 then
      return none
    let pk := us.extract 65 98
    if (Ecdsa.R1.parse pk).isNone then
      return none
    let r := Ecdsa.be us 1
    let sv := Ecdsa.be us 33
    if Mont.isZero r || Mont.isZero sv || Mont.atLeast r Ecdsa.R1.n || Mont.atLeast sv Ecdsa.R1.n then
      return none
    return some ⟨ad, cdj, us.extract 1 65, pk, ch⟩

/-- The passkey's Sui address: Blake2b-256(0x06 || key bytes as given). -/
def address (a : Authenticator) : ByteArray :=
  Blake2b.hash256 ((ByteArray.emptyWithCapacity 34).push 6 ++ a.pk)

/-- `verify_claims` against the intent-message digest: every failure is InvalidSignature. -/
def verify (a : Authenticator) (digest author : ByteArray) : Bool :=
  if author != address a then false
  else if a.challenge != digest then false
  else
    let msg := Sha256.hash (a.authenticatorData ++ Sha256.hash a.clientDataJson)
    match Ecdsa.R1.parse a.pk with
    | none => false
    | some q => Ecdsa.R1.verifyParsed q msg a.sig == Ecdsa.ok

end Passkey
