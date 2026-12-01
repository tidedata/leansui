#!/usr/bin/env python3
"""Writes tests/bls12381.lean with zui's vectors embedded, and a reference output computed from
the vectors alone (RFC 9380, fastcrypto, Mysten's certificate verdicts) to diff the official-Lean
output against. Lines the vectors do not determine (aggregate keys) are marked '?'."""
import json, sys

data, inp, out_lean, out_ref = sys.argv[1:5]

def jl(path):
    return [json.loads(l) for l in open(path) if l.strip()]

ref = []
L = []
w = L.append

w('''import Crypto.Bls12381
import Encoding.Hex

/-! BLS12-381 min-sig, against outside answers:

* RFC 9380: `expand_message_xmd` (SHA-256, including a DST over 255 bytes) and hashing to G1, both
  suites (`RO`, `NU`), from the RFC's own vectors;
* the pairing: e(g1, g2) and e(P, Q) for random points as fastcrypto computes them (all 576 bytes),
  bilinearity, and a product of pairings equal to 1;
* encodings and subgroup checks: the generators, a curve point outside G1 that blst's decoder
  refuses;
* fastcrypto's known answer (key, "Hello, world!", signature), its decode verdicts, and an
  aggregate signature over three keys with one key missing or the message changed;
* four mainnet checkpoint certificates (epoch 0: checkpoints 0 and 1; epoch 190: 16037028 and
  16037029), each checked against the aggregate of its signers' keys from the epoch's committee
  of 100 and 105 validators, and fourteen corruptions of two of them that must be refused: a bit
  of the message flipped, another checkpoint's signature, a signer dropped or added, a bit of the
  signature flipped, the signature replaced by infinity or by a curve point outside G1. Each
  verdict is the one Mysten's verification path returns (zui's `bls-cert` vectors).

The vectors are zui's (`vectors/bls12381`, `vectors/bls-group-ops`, `vectors/bls-cert`). Under the
official interpreter this takes about a minute: every multiplication of the field is interpreted. -/

open Bls

def h (s : String) : ByteArray := Hex.decode s

def decodeAll (keys : Array String) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity keys.size
  for k in keys do
    out := out.push (Hex.decode k)
  return out

def isSomeG1 (o : Option G1A) : Bool :=
  match o with
  | some _ => true
  | none => false

/-- fastcrypto's verdict for one key, message and signature. -/
def verdictOf (pk msg sig : ByteArray) : String :=
  match publicKeyOfBytes pk, signatureOfBytes sig with
  | none, _ => "pk-decode"
  | _, none => "sig-decode"
  | some k, some s => if coreVerify k msg s then "ok" else "invalid"

def showVerdict (c : Committee) (name : String) (signers : Array Nat) (msg sig : String) (showKey : Bool) : IO Unit := do
  let v := c.verifyCertificate signers (h msg) (h sig)
  if showKey then
    match c.aggregateKey signers with
    | some agg => IO.println s!"{name} {v.name} signers {agg.signers} key {Hex.encode (g2Compress agg.key)}"
    | none => IO.println s!"{name} {v.name} unknown signer"
  else
    IO.println s!"{name} {v.name}"
''')

# ------------------------------------------------------------------ RFC 9380
xmd38 = json.load(open(inp + "/bls12381/upstream/expand_message_xmd_SHA256_38.json"))
xmd256 = json.load(open(inp + "/bls12381/upstream/expand_message_xmd_SHA256_256.json"))
ro = json.load(open(inp + "/bls12381/upstream/BLS12381G1_XMD_SHA-256_SSWU_RO_.json"))
nu = json.load(open(inp + "/bls12381/upstream/BLS12381G1_XMD_SHA-256_SSWU_NU_.json"))

def lean_str(s):
    assert '"' not in s and '\\' not in s
    return '"' + s + '"'

body = []
b = body.append
b("def main : IO Unit := do")
b("  -- RFC 9380 K.1: expand_message_xmd(SHA-256)")
for f, idxs in ((xmd38, (0, 4, 9)), (xmd256, (0, 9))):
    for i in idxs:
        t = f["tests"][i]
        n = int(t["len_in_bytes"], 16)
        b("  IO.println s!\"xmd {Hex.encode (expandMessageXmd %s.toUTF8 %s.toUTF8 %d)}\"" % (lean_str(t["msg"]), lean_str(f["DST"]), n))
        ref.append("xmd " + t["uniform_bytes"])
b("  -- RFC 9380 J.9.1 and J.9.2: BLS12381G1_XMD:SHA-256_SSWU_RO_ and _NU_")
for f, fn in ((ro, "hashToG1"), (nu, "encodeToG1")):
    for i, t in enumerate(f["vectors"]):
        if fn == "encodeToG1" and i not in (0, 4):
            continue
        b("  let p := G1.toAffine (%s %s.toUTF8 %s.toUTF8)" % (fn, lean_str(t["msg"]), lean_str(f["dst"])))
        b("  IO.println s!\"h2c {Hex.encode (Fp.toBytes p.x)} {Hex.encode (Fp.toBytes p.y)}\"")
        ref.append("h2c %096x %096x" % (int(t["P"]["x"], 16), int(t["P"]["y"], 16)))

b('''  -- generators, encodings, subgroup checks
  IO.println s!"g1 {Hex.encode (g1Compress G1A.generator)} {G1A.onCurve G1A.generator} {G1.inGroup (G1.ofAffine G1A.generator)}"
  IO.println s!"g2 {Hex.encode (g2Compress G2A.generator)} {G2A.onCurve G2A.generator} {G2.inGroup (G2.ofAffine G2A.generator)}"
  let g2back := match g2FromBytes (g2Compress G2A.generator) with
    | some q => G2A.eq q G2A.generator
    | none => false
  let g1back := match g1FromBytes (g1Compress (G1A.neg G1A.generator)) with
    | some q => G1A.eq q (G1A.neg G1A.generator)
    | none => false
  IO.println s!"roundtrip {g1back} {g2back}"
  -- (0, 2) is on the curve but not in G1: the 48-byte form with x = 0 is refused by the decoder
  let zero2 : G1A := ⟨Fp.zero, Fp.ofNat 2⟩
  IO.println s!"(0,2) on curve {G1A.onCurve zero2} in G1 {G1.inGroup (G1.ofAffine zero2)} decodes {isSomeG1 (g1FromBytes ((Fast.zeroed 48 48).set! 0 0x80))}"
  IO.println s!"infinity {Hex.encode (g1Compress G1A.infinity)} {isSomeG1 (g1FromBytes (g1Compress G1A.infinity))}"''')
ref.append("g1 97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb true true")
ref.append("g2 93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8 true true")
ref.append("roundtrip true true")
ref.append("(0,2) on curve true in G1 false decodes false")
ref.append("infinity c" + "0" * 95 + " true")

# ------------------------------------------------------------------ pairing
pairs = {d["id"]: d for d in jl(data + "/pairing.jsonl")}
p11, p22, p1616 = pairs["pairing/1.1"], pairs["pairing/2.2"], pairs["pairing/16.16"]
b('''  -- the pairing, against fastcrypto (GTElement bytes)
  let e := pairing G1A.generator G2A.generator
  IO.println s!"e(g1,g2) {Hex.encode (Fp12.toBytes e)}"''')
ref.append("e(g1,g2) " + p11["out"])
for d in (p22, p1616):
    b('''  match g1FromBytes (h "%s"), g2FromBytes (h "%s") with
  | some p, some q => IO.println s!"%s {Fp12.toBytes (pairing p q) == h "%s"}"
  | _, _ => IO.println "%s decode failed"''' % (d["a"], d["b"], d["id"], d["out"], d["id"]))
    ref.append("%s true" % d["id"])
b('''  let p2 := G1.toAffine (G1.dbl (G1.ofAffine G1A.generator))
  let q2 := G2.toAffine (G2.dbl (G2.ofAffine G2A.generator))
  IO.println s!"bilinear {Fp12.eq (pairing p2 G2A.generator) (Fp12.sqr e)} {Fp12.eq (pairing G1A.generator q2) (Fp12.sqr e)} {Fp12.isOne e}"
  IO.println s!"e(P,Q)·e(-P,Q) = 1 {pairingCheck #[p2, G1A.neg p2] #[G2A.generator, G2A.generator]}"
  IO.println s!"e(P,Q)·e(P,Q) = 1 {pairingCheck #[p2, p2] #[G2A.generator, G2A.generator]}"''')
ref.append("bilinear true true false")
ref.append("e(P,Q)·e(-P,Q) = 1 true")
ref.append("e(P,Q)·e(P,Q) = 1 false")

# ------------------------------------------------------------------ fastcrypto
b('''  -- fastcrypto's known answer (sig.zig): secret key 266f…94fb
  let kpk := h "8c66dc2c1ea9e53f0985c17b4e7af19912b6d3c40e0c5920a5a12509b4eb3619f5e07ec56ea77f0b30629ba1cc72d75b139460782a5f0e2f89fb4c42b4b8a5fae3d260102220e63d0754e7e1846deefd3988eade4ed37f1385437d19de1a1618"
  let ksig := h "b11f1909aa3a53cbc90b5e181c9e8de40e45ed055fad014781dd645ed7897bee9d38038d9d92c366a145f6a8a2946c11"
  IO.println s!"kat {verify kpk "Hello, world!".toUTF8 ksig} {verify kpk "Hello, world?".toUTF8 ksig}"''')
ref.append("kat true false")
fc = {d["id"]: d for d in jl(data + "/fc-pick.jsonl")}
for vid in ("verify/0.3.pkbit", "verify/0.2.sigbit", "verify/4.3.sigbit"):
    d = fc[vid]
    b('''  IO.println s!"%s {verdictOf (h "%s") (h "%s") (h "%s")}"''' % (vid, d["pk"], d["msg"], d["sig"]))
    ref.append("%s %s" % (vid, d["verdict"]))
for vid in ("fav/5.ok", "fav/5.fewer", "fav/5.msg"):
    d = fc[vid]
    b('''  IO.println s!"%s {verifyAggregate #[%s] (h "%s") (h "%s")}"''' % (vid, ", ".join('h "%s"' % k for k in d["pks"]), d["msg"], d["sig"]))
    ref.append("%s %s" % (vid, "true" if d["ok"] else "false"))

# ------------------------------------------------------------------ certificates
for fname, picks in (("e0.jsonl", [(0, ["real"]), (1, ["real", "msg-bit", "sig-swap", "drop-signer", "add-signer", "sig-bit", "sig-inf", "sig-nonsub"])]),
                     ("e190.jsonl", [(16037028, ["real", "msg-bit", "sig-swap", "drop-signer", "add-signer", "sig-bit", "sig-inf", "sig-nonsub"]), (16037029, ["real"])])):
    lines = jl(data + "/" + fname)
    hdr = lines[0]
    ep = hdr["epoch"]
    keysname = "committee%d" % ep
    # the committee as a top-level array
    L.append("/-- Epoch %d's committee, in committee index order (%d validators). -/" % (ep, len(hdr["keys"])))
    L.append("def %s : Array String := #[\n%s]\n" % (keysname, ",\n".join('  "%s"' % k for k in hdr["keys"])))
    b("  -- epoch %d" % ep)
    b("  match Committee.ofBytes (decodeAll %s) with" % keysname)
    b('  | none => IO.println "committee %d does not decode"' % ep)
    b("  | some c =>")
    b('    IO.println s!"committee %d {c.keys.size} keys"' % ep)
    ref.append("committee %d %d keys" % (ep, len(hdr["keys"])))
    byid = {(d["seq"], d["case"]): d for d in lines[1:]}
    for seq, cases in picks:
        for case in cases:
            d = byid[(seq, case)]
            sg = "#[" + ", ".join(str(s) for s in d["signers"]) + "]"
            b('    showVerdict c "%d/%s" %s "%s" "%s" %s' % (seq, case, sg, d["msg"], d["sig"], "true" if case == "real" else "false"))
            if case == "real":
                ref.append("%d/%s %s signers %d key ?" % (seq, case, d["verdict"], len(set(d["signers"]))))
            else:
                ref.append("%d/%s %s" % (seq, case, d["verdict"]))

open(out_lean, "w").write("\n".join(L) + "\n" + "\n".join(body) + "\n")
open(out_ref, "w").write("\n".join(ref) + "\n")
