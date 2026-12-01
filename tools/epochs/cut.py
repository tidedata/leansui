#!/usr/bin/env python3
"""Writes a copy of an epoch bundle that keeps only its first N entries (epochs 0 to N-1).

Used to test how `leansui` extends a stale bundle from the sources: a bundle cut a few epochs
short makes the follower find, fetch and verify those epochs' last checkpoints itself.

    python3 -I tools/epochs/cut.py data/epochs/mainnet.epochs OUT N
"""
import struct
import sys


def main():
    src, dst, keep = sys.argv[1], sys.argv[2], int(sys.argv[3])
    d = open(src, "rb").read()
    assert d[:8] == b"SUIEPOCH" and struct.unpack_from("<I", d, 8)[0] == 1
    o = 12
    gl = struct.unpack_from("<I", d, o)[0]
    o += 4 + gl
    kc = struct.unpack_from("<I", d, o)[0]
    o += 4 + 96 * kc
    count_at = o
    n = struct.unpack_from("<I", d, o)[0]
    o += 4
    if keep > n:
        sys.exit(f"the bundle has only {n} entries")
    for _ in range(keep):
        pl = struct.unpack_from("<I", d, o)[0]
        o += 4 + pl
        m = struct.unpack_from("<H", d, o)[0]
        o += 2 + 6 * m
        for _ in range(2):
            ln = struct.unpack_from("<I", d, o)[0]
            o += 4 + ln
    out = d[:count_at] + struct.pack("<I", keep) + d[count_at + 4:o]
    open(dst, "wb").write(out)
    print(f"{dst}: {keep} of {n} entries, {len(out)} bytes")


if __name__ == "__main__":
    main()
