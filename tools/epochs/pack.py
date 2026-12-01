#!/usr/bin/env python3
"""Packs end-of-epoch certified summaries into the bundle `lib/Sui/Bundle.lean` reads.

    python3 -I tools/epochs/pack.py GENESIS.chk OUT LINES...

LINES files hold `<epoch> <seq> <summary hex> <signature-info hex>` lines (corpus_eoe.py,
bucket_eoe.py); together they must cover epochs 0, 1, ... without a gap. GENESIS.chk is the
genesis checkpoint blob (tests/fixtures/chk/0.chk, the bucket's 0.chk). The format is described
in lib/Sui/Bundle.lean. Packing checks only the shape; `epochs walk OUT` checks the certificates.
"""
import struct
import sys


def uleb(b, i):
    v = 0
    s = 0
    while True:
        x = b[i]
        i += 1
        v |= (x & 0x7F) << s
        s += 7
        if x < 0x80:
            return v, i


def commitments(b, i):
    n, i = uleb(b, i)
    for _ in range(n):
        _, i = uleb(b, i)
        assert b[i] == 32
        i += 33
    return i


def split(summary):
    """(head, [(key, stake)], tail): head ends after the committee's ULEB length."""
    b = summary
    i = 24
    assert b[i] == 32
    i += 33
    if b[i] == 1:
        i += 34
    else:
        i += 1
    i += 40
    i = commitments(b, i)
    assert b[i] == 1, "not an end-of-epoch summary"
    n, i = uleb(b, i + 1)
    head = b[:i]
    members = []
    for _ in range(n):
        assert b[i] == 96
        members.append((b[i + 1:i + 97], struct.unpack_from("<Q", b, i + 97)[0]))
        i += 105
    return head, members, b[i:]


def main():
    genesis = open(sys.argv[1], "rb").read()
    out_path = sys.argv[2]
    entries = {}
    for path in sys.argv[3:]:
        for line in open(path):
            if not line.strip():
                continue
            epoch, seq, s, g = line.split()
            entries[int(epoch)] = (int(seq), bytes.fromhex(s), bytes.fromhex(g))
    n = len(entries)
    assert sorted(entries) == list(range(n)), "epochs must be 0..n-1 without a gap"
    parts = []
    keys = set()
    for e in range(n):
        seq, s, g = entries[e]
        assert struct.unpack_from("<QQ", s, 0) == (e, seq)
        head, members, tail = split(s)
        keys.update(k for k, _ in members)
        parts.append((head, members, tail, g))
    table = sorted(keys)
    index = {k: i for i, k in enumerate(table)}
    assert len(table) < 65536
    out = bytearray(b"SUIEPOCH")
    out += struct.pack("<II", 1, len(genesis)) + genesis
    out += struct.pack("<I", len(table)) + b"".join(table)
    out += struct.pack("<I", n)
    for head, members, tail, g in parts:
        out += struct.pack("<I", len(head)) + head
        out += struct.pack("<H", len(members))
        for k, stake in members:
            assert stake < 1 << 32
            out += struct.pack("<HI", index[k], stake)
        out += struct.pack("<I", len(tail)) + tail
        out += struct.pack("<I", len(g)) + g
    open(out_path, "wb").write(out)
    sys.stderr.write("%s: %d bytes, %d epochs (0 to %d), %d distinct keys, genesis %d bytes\n"
                     % (out_path, len(out), n, n - 1, len(table), len(genesis)))


main()
