#!/usr/bin/env python3
"""Checks both forms of leanc's x86-64 `Fast.mulMont381` kernel (mulx/adcx/adox, and mul/adc) against
the Lean definition, by running the kernel's bytes from a compiled binary in emu.py.

    tools/x86emu/mont381.py BINARY [COUNT]

BINARY is any x86-64 ELF or Mach-O that leanc compiled from a program calling `Fast.mulMont381`
(tests/fast.lean is one). The kernel is found by its constants (p's six words and -p^-1 mod 2^64, which
lie just before its entry). Each run sets the feature word the kernel keeps in the runtime page, so
both forms run whatever this machine is; a third set of runs leaves it at 0 and answers `cpuid` with
and without BMI2+ADX, and as a processor without leaf 7 does, so the detection runs too.

The reference is Fast.Ref.mulMont381 transcribed: six rounds, each word exact, the top word modulo
2^64, then `sub p`. It is also checked against Montgomery multiplication itself on reduced inputs.
"""
import os
import random
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emu import Machine, M64  # noqa: E402

P = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
Q = [(P >> (64 * i)) & M64 for i in range(6)]
INV = (-pow(P, -1, 1 << 64)) % (1 << 64)
FEATURES = 0x20000020

def words(x):
    return [(x >> (64 * i)) & M64 for i in range(6)]

def num(w):
    return sum(v << (64 * i) for i, v in enumerate(w))

def ref(a, b):
    """Fast.Ref.mulMont381 on six-word lists."""
    t = [0] * 6
    for i in range(6):
        x = [0] * 7
        ca = 0
        for j in range(6):
            v = a[j] * b[i] + t[j] + ca
            x[j], ca = v & M64, v >> 64
        m = (x[0] * INV) & M64
        cm = (x[0] + m * Q[0]) >> 64
        nt = [0] * 6
        for j in range(1, 6):
            v = x[j] + m * Q[j] + cm
            nt[j - 1], cm = v & M64, v >> 64
        nt[5] = (cm + ca) & M64
        t = nt
    d = num(t) - P
    return t if d < 0 else words(d)

def find_kernel(path):
    data = open(path, "rb").read()
    pat = struct.pack("<7Q", *(Q + [INV]))
    off = data.find(pat)
    if off < 0:
        sys.exit("%s: no Fast.mulMont381 kernel (its constants are not there)" % path)
    if data[:4] == b"\x7fELF":
        base = 0x400000  # leanc's ELF: the file from offset 0 at 0x400000
    else:
        base = 0x400000  # leanc's x86-64 Mach-O keeps the same addresses (__TEXT from offset 0)
    return base + off + len(pat), base + len(data)

def main():
    path = sys.argv[1]
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    entry, end = find_kernel(path)
    rng = random.Random(381)
    edges = [0, 1, P - 1, (1 << 384) % P, (1 << 768) % P, (1 << 383) % P, P, P + 1, (1 << 384) - 1,
             num([M64] * 5 + [0x1A0111EA397FE699])]
    cases = [(x, y) for x in edges for y in edges]
    while len(cases) < count:
        k = rng.randrange(4)
        lim = P if k == 0 else (1 << 384)
        cases.append((rng.randrange(lim), rng.randrange(lim)))
    for x, y in cases[:50]:
        if x < P and y < P:
            assert num(ref(words(x), words(y))) == x * y * pow(1 << 384, -1, P) % P
    results = {}
    # (a processor whose highest basic leaf is below 7 answers leaf 7 as that leaf: those bits are not features)
    below7 = {0: (2, 0, 0, 0), 2: (0x665B5001, 0xFFFFFFFF, 0, 0x2C307D), 7: (0, 0x80100, 0, 0)}
    for label, preset, ebx, table, want in (("mulx/adcx/adox", 2, 0, None, 2), ("mul/adc", 1, 0, None, 1),
                                            ("detected: BMI2+ADX", 0, 0x80100, None, 2),
                                            ("detected: neither", 0, 0, None, 1),
                                            ("detected: BMI2 only", 0, 0x100, None, 1),
                                            ("detected: no leaf 7", 0, 0, below7, 1)):
        m = Machine.from_binary(path, entry, min(entry + 0x1800, end), cpuid7_ebx=ebx, cpuid=table)
        bad = 0
        n = len(cases) if preset else 200
        for x, y in cases[:n]:
            m.store(FEATURES, 4, preset)
            m.store(0x1000, 48, x)
            m.store(0x2000, 48, y)
            m.call(entry, rdi=0x3000, rsi=0x1000, rdx=0x2000, rbx=0x1111, rbp=0x2222, r12=0x3333, r13=0x4444,
                   r14=0x5555, r15=0x6666)
            got = [m.load(0x3000 + 8 * j, 8) for j in range(6)]
            kept = [m.r[k] for k in ("rbx", "rbp", "r12", "r13", "r14", "r15")]
            if got != ref(words(x), words(y)) or kept != [0x1111, 0x2222, 0x3333, 0x4444, 0x5555, 0x6666]:
                bad += 1
        chosen = m.load(FEATURES, 4)
        results[label] = bad + (chosen != want)
        print("%-20s %5d products, %d wrong; feature word afterwards %d%s; %d instructions run, %d distinct" %
              (label, n, bad, chosen, "" if chosen == want else " (should be %d)" % want, m.steps, len(m.seen)))
    sys.exit(1 if any(results.values()) else 0)

if __name__ == "__main__":
    main()
