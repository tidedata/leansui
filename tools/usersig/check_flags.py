#!/usr/bin/env python3
"""Compare the generated protocol flags with the flags in every sig-corpus header.

Each `vectors/sig-corpus/<seq>.jsonl.zst` header carries the protocol version and the
VerifyParams flags the Rust truth tool used (from the real sui-protocol-config):

    python3 check_flags.py flags.json /path/to/sui-corpus
"""
import json
import os
import subprocess
import sys

ZSTD = "/opt/homebrew/bin/zstd" if os.path.exists("/opt/homebrew/bin/zstd") else "zstd"


def main():
    table = json.load(open(sys.argv[1]))
    root = os.path.join(sys.argv[2], "vectors/sig-corpus")
    seen = {}
    names = [n for n in os.listdir(root) if n.endswith(".jsonl.zst")]
    for n in names:
        p = subprocess.Popen([ZSTD, "-dc", os.path.join(root, n)], stdout=subprocess.PIPE)
        first = p.stdout.readline()
        p.kill()
        p.wait()
        h = json.loads(first)
        f = h["flags"]
        key = (h["pv"], json.dumps(f, sort_keys=True))
        seen[key] = seen.get(key, 0) + 1
    bad = 0
    for (pv, fj), count in sorted(seen.items()):
        f = json.loads(fj)
        m = table[str(pv)]
        def norm(k, v):
            return sorted(v or []) if k == "zklogin_supported_providers" else v
        diff = [k for k in m if norm(k, m[k]) != norm(k, f.get(k))]
        if diff:
            bad += 1
            print("pv %d (%d checkpoints): differs in %s" % (pv, count, diff))
    print("%d headers, %d protocol versions, %d differ" % (len(names), len({pv for pv, _ in seen}), bad))


if __name__ == "__main__":
    main()
