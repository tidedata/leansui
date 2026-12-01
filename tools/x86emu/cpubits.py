#!/usr/bin/env python3
"""Checks the code leanc writes for `Fast.cpuBits` on x86-64 by running it, decoded by objdump, in emu.py
on processors and operating systems no machine here is.

    tools/x86emu/cpubits.py BINARY...

Each BINARY is an x86-64 ELF or Mach-O from leanc that uses `Fast.cpuBits` (tests/fast.lean does, through
`Fast.wide`). The code is found by its `xgetbv`: from the `push rbx` before it to the `pop rbx` after.

What it must answer is CPUID leaf 7 (`ebx` low, `ecx` high) with
* leaf 7 taken as 0 when leaf 0 says the processor has no leaf 7: a leaf above the highest one answers
  as the highest does (Intel SDM, CPUID), so its bits would be another leaf's;
* AVX2 (bit 5) cleared unless the system keeps the AVX state: CPUID.1:ECX OSXSAVE and XCR0 bits 1 and 2
  (SDM 14.3). SHA (bit 29, `Fast.sha`) is kept either way: the SHA routine is SSE and SHA instructions
  only (Goldmont, Goldmont Plus and Tremont have SHA and no AVX at all); the code notes in the runtime
  page word 0x28 (VEX_STATE in leanc/gen.c) whether the AVX state is kept, 1 or else 0, and the routine
  begins with `vzeroupper` only when it is;
* AVX-512 F, DQ, IFMA, BW, VL (bits 16, 17, 21, 30, 31) cleared unless the system keeps the opmask and
  zmm state too (XCR0 & 0xE6 = 0xE6), or, on macOS, which turns that state on for a thread only when
  the thread first uses it, unless the system layer says it will (`DarwinX64.avx512`: the call is
  answered here by each value in turn).
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emu import Machine, disassemble  # noqa: E402

AVX512 = (1 << 16) | (1 << 17) | (1 << 21) | (1 << 30) | (1 << 31)
AVX2 = 1 << 5
VEX_STATE = 0x20000000 + 0x28
OSXSAVE = 1 << 27
LEAF2 = (0x665B5001, 0x00F0B5FF, 0, 0x2C307D)  # a Nehalem's cache descriptors: BMI2, AVX2, IFMA set

def full(top, ebx7, ecx7, leaf1_ecx=OSXSAVE):
    return {0: (top, 0x756E6547, 0x6C65746E, 0x49656E69), 1: (0x906EA, 0, leaf1_ecx, 0), 2: LEAF2,
            6: (0x77, 2, 9, 0), 7: (0, ebx7, ecx7, 0)}

# (name, the cpuid table, XCR0)
CASES = [
    ("AVX-512, IFMA, SHA; the system keeps zmm", full(0x1F, 0xFFFFFFFF, 0x12345678), 0xE7),
    ("the same without OSXSAVE", full(0x1F, 0xFFFFFFFF, 0x12345678, 0), 0xE7),
    ("OSXSAVE, XCR0 = x87 and SSE only", full(0x1F, 0xFFFFFFFF, 0x12345678), 0x3),
    ("OSXSAVE, XCR0 without SSE", full(0x1F, 0xFFFFFFFF, 0x12345678), 0x5),
    ("AVX2 and SHA kept, zmm not", full(0x1F, 0xFFFFFFFF, 0x12345678), 0x7),
    ("zmm but no opmask", full(0x1F, 0xFFFFFFFF, 0x12345678), 0xC7),
    ("SHA and AVX2 only", full(0x1F, 0x20000120, 0), 0x7),
    ("SHA without AVX (Goldmont Plus: leaf 1 without AVX, XCR0 = x87 and SSE)",
     full(0x18, 0x2294E283, 0x40400004, OSXSAVE), 0x3),
    ("SHA without AVX and without OSXSAVE", full(0x18, 0x2294E283, 0x40400004, 0), 0x3),
    ("highest basic leaf 2 (Limit CPUID Maxval)", full(2, 0xFFFFFFFF, 0xFFFFFFFF), 0xE7),
    ("highest basic leaf 6 (Pentium 4)", full(6, 0xFFFFFFFF, 0xFFFFFFFF), 0xE7),
    ("highest basic leaf 7", full(7, 0xD0230128, 0x40), 0xE7),
]

def expected(table, xcr0, darwin):
    top = table[0][0]
    ebx, ecx = (table[7][1], table[7][2]) if top >= 7 else (0, 0)
    avx = table[1][2] & OSXSAVE != 0 and xcr0 & 6 == 6
    zmm = avx and (xcr0 & 0xE6 == 0xE6 or darwin)
    if not zmm:
        ebx &= ~AVX512
    if not avx:
        ebx &= ~AVX2
    return ebx | ecx << 32, int(avx)

def find(path):
    code, nxt = disassemble(path, 0, 1 << 40)
    order = sorted(code)
    found = []
    for i, a in enumerate(order):
        if code[a][0] != "xgetbv":
            continue
        j = i
        while j > 0 and code[order[j]] != ("push", "rbx"):
            j -= 1
        k, depth = j, 0  # the pop that matches that push, the code being straight-line in between
        while k < len(order) - 1:
            depth += {"push": 1, "pop": -1}.get(code[order[k]][0], 0)
            if depth == 0:
                break
            k += 1
        if not any(code[order[x]][0] == "cpuid" for x in range(j, i)):
            continue
        calls = [int(code[order[x]][1].split()[0], 0) for x in range(j, k) if code[order[x]][0] == "call"]
        found.append((order[j], order[k + 1], calls))
    if not found:
        sys.exit("%s: no Fast.cpuBits code (no xgetbv after a cpuid)" % path)
    return found

def main():
    bad = 0
    for path in sys.argv[1:]:
        copies = find(path)
        print("%s: %d copies of the code" % (os.path.basename(path), len(copies)))
        for copy, (start, stop, calls) in enumerate(copies):
            if len(calls) > 1:
                sys.exit("%s: %d calls in the cpuBits code at %#x" % (path, len(calls), start))
            answers = [0, 1] if calls else [None]
            for name, table, xcr0 in CASES:
                for darwin in answers:
                    m = Machine.from_binary(path, start, stop + 16, cpuid=table, xcr0=xcr0,
                                            stubs={calls[0]: darwin} if calls else None)
                    m.r["rbx"] = 0x0123456789ABCDEF
                    m.store(VEX_STATE, 4, 0xFFFFFFFF)
                    m.run(start, stop)
                    want, want_vex = expected(table, xcr0, bool(darwin))
                    got, vex = m.r["rax"], m.load(VEX_STATE, 4)
                    ok = got == want and vex == want_vex and m.r["rbx"] == 0x0123456789ABCDEF
                    bad += not ok
                    label = name if darwin is None else "%s; the system layer says %d" % (name, darwin)
                    if copy and ok:
                        continue
                    print("%-4s %s: %s: %#x%s" % ("ok" if ok else "FAIL", os.path.basename(path), label, got,
                                                 "" if ok else " (should be %#x, rbx %#x; VEX_STATE %#x, should be %d)" % (
                                                     want, m.r["rbx"], vex, want_vex)))
    print("%d wrong" % bad)
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
