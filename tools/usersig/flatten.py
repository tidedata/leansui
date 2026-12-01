#!/usr/bin/env python3
"""Flatten zui's signature conformance vectors into the line format `usersigconf` reads.

zui's suites (`src/crypto/sig/conformance.zig`, `src/crypto/zk/conformance.zig`) read JSON
lines written by Rust truth tools. This turns them into tab-separated lines (bytes in hex,
strings in hex of their UTF-8, `-` for null) so the Lean side needs no JSON parser:

    flatten.py sigvec  FILE...            sig-vectors: vectors.jsonl, user.jsonl, zk/NNN.jsonl[.zst]
    flatten.py poseidon FILE              vectors/poseidon/fastcrypto.jsonl
    flatten.py zkfns JWKS FNS ITEMS...    vectors/zklogin: jwks.jsonld, fns.jsonl (or -), *.items.jsonl
    flatten.py groth16 FILE               vectors/groth16/bn254.jsonl
    flatten.py corpus CORPUS SEQ...       vectors/sig-corpus/<seq>.jsonl.zst against chk/<seq>.chk
    flatten.py corpus CORPUS --shard K/N  every sig-corpus file whose index is K modulo N

Output goes to stdout; pipe it into `.lake/build/bin/usersigconf`.
"""
import json
import os
import subprocess
import sys

ZSTD = None
for cand in ("/opt/homebrew/bin/zstd", "/usr/local/bin/zstd", "/usr/bin/zstd"):
    if os.path.exists(cand):
        ZSTD = cand
        break


def lines_of(path):
    if path.endswith(".zst"):
        if ZSTD is None:
            sys.exit("zstd not found")
        out = subprocess.run([ZSTD, "-dc", path], check=True, stdout=subprocess.PIPE).stdout
        text = out.decode("utf-8")
    else:
        with open(path, encoding="utf-8") as f:
            text = f.read()
    for line in text.split("\n"):
        if line.strip():
            yield line


def sh(s):
    """A string as hex of its UTF-8; None as '-'."""
    if s is None:
        return "-"
    return s.encode("utf-8").hex()


def hx(s):
    """Hex as given (empty allowed); None as '-'."""
    return "-" if s is None else s


def flags_of(f):
    delta = f.get("zklogin_max_epoch_upper_bound_delta")
    provs = ";".join(f.get("zklogin_supported_providers") or [])
    return ",".join([
        "1" if f["accept_zklogin_in_multisig"] else "0",
        "1" if f["accept_passkey_in_multisig"] else "0",
        "1" if f["accept_mldsa65_in_multisig"] else "0",
        "1" if f["additional_multisig_checks"] else "0",
        "1" if f["validate_zklogin_public_identifier"] else "0",
        "1" if f["verify_legacy_zklogin_address"] else "0",
        "-" if delta is None else str(delta),
        str(f.get("zklogin_circuit_mode", 0)),
        provs,
    ])


def aliases_of(al):
    # [[signer, [alias, ...]], ...] -> signer:a1,a2;signer2:...
    return ";".join(p[0] + ":" + ",".join(p[1]) for p in (al or []))


def out(*fields):
    sys.stdout.write("\t".join(str(x) for x in fields) + "\n")


class JwkState:
    def __init__(self):
        self.cur = None

    def set(self, jwks):
        key = json.dumps(jwks, sort_keys=True)
        if key == self.cur:
            return
        self.cur = key
        out("jreset")
        for j in jwks:
            out("jwk", sh(j["iss"]), sh(j["kid"]), sh(j["n"]))


def sigvec(paths):
    js = JwkState()
    for p in paths:
        for line in lines_of(p):
            v = json.loads(line)
            op = v["op"]
            i = v["id"]
            if op == "ed25519_sign":
                out("ed_sign", i, v["sk"], v["msg"], v["out"])
            elif op == "ed25519_verify":
                out("ed_verify", i, v["pk"], v["msg"], v["sig"], v["v"])
            elif op == "ed25519_batch":
                items = ";".join(",".join(t) for t in v["items"])
                out("ed_batch", i, v["v"], items if items else "-")
            elif op in ("secp256k1_verify", "secp256r1_verify"):
                out("ec_verify", i, op[7], "s" if v["h"] == "sha256" else "k", v["pk"], v["msg"], v["sig"], v["v"])
            elif op in ("secp256k1_recover", "secp256r1_recover"):
                out("ec_recover", i, op[7], "s" if v["h"] == "sha256" else "k", v["msg"], v["sig"], v["v"], hx(v.get("out")))
            elif op == "user_sig":
                jw = v.get("jwks")
                if jw is not None:
                    js.set(jw)
                out("user_sig", i, flags_of(v["flags"]), v.get("epoch") or 0, "0" if jw is None else "1",
                    v["author"], v["sig"], v["msg"], v["v"], hx(v.get("addr")))
            elif op == "user_tx":
                idx = v.get("idx")
                out("user_tx", i, flags_of(v["flags"]), v["msg"], ",".join(v["sigs"]) if v["sigs"] else "-",
                    aliases_of(v.get("aliases")) or "-", v["v"], "-" if idx is None else ",".join(str(x) for x in idx) or "*")
            else:
                out("unknown", i, op)


def poseidon(path):
    for line in lines_of(path):
        v = json.loads(line)
        ins = ",".join(v["in"])
        out("pos", v["id"], v["fn"], ins if ins else "-", hx(v.get("out")), sh(v.get("err")))


def res_text(x):
    if x is True:
        return "true"
    if x is False:
        return "false"
    if x is None:
        return "null"
    return x


def zkfns(jwks, fns, items):
    for line in lines_of(jwks):
        o = json.loads(line)
        out("gjwk", sh(o["iss"]), sh(o["kid"]), sh(o["n"]))
    for line in ([] if fns == "-" else lines_of(fns)):
        o = json.loads(line)
        f = o["fn"]
        i = o["id"]
        if f == "ascii":
            out("zk_ascii", i, sh(o["s"]), o["max"], hx(o.get("out")), sh(o.get("err")))
        elif f == "dec":
            out("zk_dec", i, sh(o["s"]), hx(o.get("fr")), sh(o.get("fr_err")), sh(o.get("fq")), sh(o.get("fq_err")))
        elif f == "addr":
            out("zk_addr", i, sh(o["seed"]), sh(o["iss"]), o["padded"], o["unpadded"])
        elif f == "seed":
            out("zk_seed", i, sh(o["salt"]), sh(o["name"]), sh(o["value"]), sh(o["aud"]), sh(o.get("out")), sh(o.get("err")))
        elif f == "nonce":
            out("zk_nonce", i, o["pk"], o["max_epoch"], sh(o["rnd"]), sh(o.get("out")), sh(o.get("err")))
        elif f == "checkid":
            out("zk_checkid", i, o["addr"], sh(o["name"]), sh(o["value"]), sh(o["aud"]), sh(o["iss"]), sh(o["pin"]), sh(res_text(o["res"])))
        elif f == "checkiss":
            out("zk_checkiss", i, o["addr"], sh(o["seed"]), sh(o["iss"]), sh(res_text(o["res"])))
        else:
            out("unknown", i, f)
    for p in items:
        for line in lines_of(p):
            o = json.loads(line)
            r = o["res"]
            x = o.get("xjwk")
            xs = "-" if not isinstance(x, dict) else ",".join([sh(x["iss"]), sh(x["kid"]), sh(x["n"])])
            delta = o.get("delta")
            out("zk_item", o["id"], o["sender"], o["epoch"], "-" if delta is None else delta,
                "1" if o["jwks"] else "0", xs, o["auth"],
                sh(r.get("parse")), sh(r.get("iss")), sh(r.get("kid")),
                "-" if r.get("max_epoch") is None else r["max_epoch"], hx(r.get("eph")), hx(r.get("unpadded")),
                hx(r.get("padded")), sh(r.get("sender_match")),
                "-" if r.get("epoch_ok") is None else ("true" if r["epoch_ok"] else "false"),
                sh(r.get("v1")), sh(r.get("both")), sh(r.get("v2")))


def groth16(path):
    for line in lines_of(path):
        o = json.loads(line)
        if o.get("curve") != "bn254":
            out("skip", o["id"], "bls12381")
            continue
        if o["op"] == "prepare":
            pvk = o.get("pvk")
            nin = o.get("nin")
            out("g16_prepare", o["id"], o["vk"], "-" if pvk is None else ",".join(pvk), sh(o.get("err")),
                "-" if nin is None else nin, sh(o.get("nin_err")))
        else:
            out("g16_verify", o["id"], ",".join(o["pvk"]), o["inputs"] or "", o["proof"], sh(res_text(o["res"])))


def corpus(root, seqs):
    js = JwkState()
    auxdir = os.path.join(root, "vectors/sig-corpus/aux-src")
    aux = sorted(int(x.split(".")[0]) for x in os.listdir(auxdir) if x.endswith(".chk")) if os.path.isdir(auxdir) else []
    # aux-src/SOURCE lists first the checkpoints that wrote AddressAliases objects: not JWK sets
    src = os.path.join(auxdir, "SOURCE")
    if os.path.exists(src):
        alias = set()
        for ln in open(src):
            if " wrote 0x" in ln and "v" in ln:
                alias.add(int(ln.split(".")[0]))
        aux = [a for a in aux if a not in alias]
    for seq in seqs:
        path = os.path.join(root, "vectors/sig-corpus/%d.jsonl" % seq)
        if not os.path.exists(path):
            path += ".zst"
        it = lines_of(path)
        hdr = json.loads(next(it))
        if hdr["k"] != "Header" or hdr["seq"] != seq:
            sys.exit("bad header in %s" % path)
        js.set(hdr.get("jwks") or [])
        if hdr.get("jwks"):
            # the checkpoint that wrote the authenticator state version current here
            prior = [a for a in aux if a <= seq]
            if prior:
                out("ajwk", os.path.join(auxdir, "%d.chk" % prior[-1]))
        out("ckpt", seq, hdr["epoch"], flags_of(hdr["flags"]), os.path.join(root, "chk/%d.chk" % seq))
        for text in it:
            l = json.loads(text)
            if l["k"] == "tx":
                idx = l.get("idx")
                out("ctx", "%d/tx%d" % (seq, l["tx"]), l["tx"], "1" if l.get("system") else "0",
                    ",".join(l.get("signers") or []) or "-", aliases_of(l.get("aliases")) or "-", l["v"],
                    "-" if idx is None else (",".join(str(x) for x in idx) or "*"))
            else:
                m = l.get("m")
                out("csig", "%d/tx%d/sig%d/%s" % (seq, l["tx"], l["sig"], m or "orig"), l["tx"], l["sig"],
                    m or "-", l["author"], l["v"], hx(l.get("addr")))
        sys.stdout.flush()


def main():
    a = sys.argv[1:]
    if not a:
        sys.exit(__doc__)
    if a[0] == "sigvec":
        sigvec(a[1:])
    elif a[0] == "poseidon":
        poseidon(a[1])
    elif a[0] == "zkfns":
        zkfns(a[1], a[2], a[3:])
    elif a[0] == "groth16":
        groth16(a[1])
    elif a[0] == "corpus":
        root = a[1]
        if len(a) > 2 and a[2] == "--shard":
            k, n = (int(x) for x in a[3].split("/"))
            names = sorted(os.listdir(os.path.join(root, "vectors/sig-corpus")))
            seqs = sorted(int(x.split(".")[0]) for x in names if x.endswith(".jsonl.zst"))
            seqs = [s for i, s in enumerate(seqs) if i % n == k]
        else:
            seqs = [int(x) for x in a[2:]]
        corpus(root, seqs)
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    try:
        main()
    except BrokenPipeError:
        pass
