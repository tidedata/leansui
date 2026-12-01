#!/usr/bin/env python3
"""Checks leanc's AVX-512 IFMA `Fast.fpMul8` routine (eight Montgomery products modulo BLS12-381's p in
52-bit digits) by running its bytes, decoded by objdump, in emu.py.

    tools/x86emu/fpmul8.py BINARY [CALLS]

BINARY is an x86-64 ELF or Mach-O from leanc that calls `Fast.fpMul8` (tests/fast.lean does); the
routine is found by its constants (p's eight 52-bit digits, -p^-1 mod 2^52 and the 52-bit mask),
which lie just before its entry. Each call gets random digits (some lanes below p, some any 416-bit
number, some digits with bits set above the 52 that must not be looked at), separate and overlapping
operands, and is held to REDC with R = 2^416 reduced once (Fast.Ref.fpMul8's statement), lane by lane.
"""
import os
import random
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emu import Machine, M64  # noqa: E402

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
R = 1 << 416
PINV = (-pow(P, -1, R)) % R
MASK = (1 << 52) - 1
P52 = [(P >> (52 * j)) & MASK for j in range(8)]

def redc(t):
    m = (t % R) * PINV % R
    u = (t + m * P) // R
    return u - P if u >= P else u

def find(path):
    data = open(path, "rb").read()
    pat = struct.pack("<10Q", *(P52 + [(-pow(P, -1, 1 << 52)) % (1 << 52), MASK]))
    off = data.find(pat)
    if off < 0:
        sys.exit("%s: no Fast.fpMul8 routine (its constants are not there)" % path)
    return 0x400000 + off + len(pat), 0x400000 + len(data)

def lanes(mem, base):
    """The eight numbers in eight registers from `base`, digits cut to 52 bits."""
    return [sum((mem.load(base + 64 * j + 8 * e, 8) & MASK) << (52 * j) for j in range(8)) for e in range(8)]

def main():
    path = sys.argv[1]
    calls = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    entry, end = find(path)
    m = Machine.from_binary(path, entry, min(entry + 0x2000, end))
    rng = random.Random(416)
    bad = 0
    A, B, D = 0x100000, 0x100400, 0x100800
    for c in range(calls):
        for base in (A, B):
            for e in range(8):
                x = rng.randrange(P) if e < 4 else rng.randrange(R)
                for j in range(8):
                    junk = (rng.getrandbits(12) << 52) if (e == 6 and c % 3 == 0) else 0
                    m.store(base + 64 * j + 8 * e, 8, ((x >> (52 * j)) & MASK) | junk)
        a, b = lanes(m, A), lanes(m, B)
        # d separate, d = a, d = b in turn
        dst = (D, A, B)[c % 3]
        m.call(entry, rdi=dst, rsi=A, rdx=B, rax=0x7777)
        got = [[m.load(dst + 64 * j + 8 * e, 8) for j in range(8)] for e in range(8)]
        for e in range(8):
            want = redc(a[e] * b[e])
            digits = [(want >> (52 * j)) & MASK for j in range(8)]
            if got[e] != digits or m.r["rax"] != 0x7777:
                bad += 1
    print("fpMul8: %d calls of eight products, %d wrong lanes; %d instructions run, %d distinct" %
          (calls, bad, m.steps, len(m.seen)))
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
