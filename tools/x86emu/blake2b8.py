#!/usr/bin/env python3
"""Checks leanc's AVX-512 `Fast.blake2b8` routine (BLAKE2b's compression function on eight lanes) by
running its bytes, decoded by objdump, in emu.py.

    tools/x86emu/blake2b8.py BINARY [CALLS]

BINARY is an x86-64 ELF or Mach-O from leanc that calls `Fast.blake2b8` (tests/blake2b.lean does);
the routine is found by BLAKE2b's IV, which lies just before its entry. Two checks:

1. random registers 0-25 (chaining words, blocks, counters, last-block flags), against the
   compression function written here from RFC 7693 (and Fast.Ref.blake2b8's layout): registers 0-7
   must be the eight lanes' new chaining words and every other byte of the array must be unchanged;
2. whole BLAKE2b-256 digests of messages of mixed lengths, eight lanes driven as
   Blake2b.hash256Lanes drives them, against Python's hashlib.
"""
import hashlib
import os
import random
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from emu import Machine, M64  # noqa: E402

IV = [0x6A09E667F3BCC908, 0xBB67AE8584CAA73B, 0x3C6EF372FE94F82B, 0xA54FF53A5F1D36F1,
      0x510E527FADE682D1, 0x9B05688C2B3E6C1F, 0x1F83D9ABFB41BD6B, 0x5BE0CD19137E2179]
SIGMA = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4], [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13], [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11], [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5], [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]
ARR = 0x100000  # the byte array object; its bytes from ARR + 24

def rotr(x, n):
    return ((x >> n) | (x << (64 - n))) & M64

def compress(h, m, t, f):
    v = list(h) + IV[:]
    v[12] ^= t
    v[14] ^= f
    def g(a, b, c, d, x, y):
        v[a] = (v[a] + v[b] + x) & M64
        v[d] = rotr(v[d] ^ v[a], 32)
        v[c] = (v[c] + v[d]) & M64
        v[b] = rotr(v[b] ^ v[c], 24)
        v[a] = (v[a] + v[b] + y) & M64
        v[d] = rotr(v[d] ^ v[a], 16)
        v[c] = (v[c] + v[d]) & M64
        v[b] = rotr(v[b] ^ v[c], 63)
    for r in range(12):
        s = SIGMA[r % 10]
        for i, (a, b, c, d) in enumerate([(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
                                          (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]):
            g(a, b, c, d, m[s[2 * i]], m[s[2 * i + 1]])
    return [h[i] ^ v[i] ^ v[i + 8] for i in range(8)]

def find(path):
    data = open(path, "rb").read()
    pat = struct.pack("<8Q", *IV)
    off = data.find(pat)
    if off < 0:
        sys.exit("%s: no Fast.blake2b8 routine (its constants are not there)" % path)
    return 0x400000 + off + len(pat), 0x400000 + len(data)

class Kernel:
    def __init__(self, path):
        entry, end = find(path)
        self.entry = entry
        self.m = Machine.from_binary(path, entry, min(entry + 0x3000, end))

    def run(self, regs):
        """regs: 26 * 64 bytes. Returns the array's bytes afterwards."""
        m = self.m
        for i, byte in enumerate(regs):
            m.mem[ARR + 24 + i] = byte
        m.call(self.entry, rax=ARR)
        if m.r["rax"] != ARR:
            raise SystemExit("rax not kept")
        return bytes(m.mem.get(ARR + 24 + i, 0) for i in range(len(regs)))

def lane_words(b, slot0, e, n):
    return [struct.unpack_from("<Q", b, 64 * (slot0 + k) + 8 * e)[0] for k in range(n)]

def main():
    path = sys.argv[1]
    calls = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    k = Kernel(path)
    rng = random.Random(2)
    bad = 0
    for c in range(calls):
        regs = bytearray(rng.randbytes(26 * 64))
        for e in range(8):  # flags: all ones or zero; counters: any
            struct.pack_into("<Q", regs, 64 * 25 + 8 * e, M64 if rng.random() < 0.5 else 0)
        got = k.run(bytes(regs))
        want = bytearray(regs)
        for e in range(8):
            h = lane_words(regs, 0, e, 8)
            mw = list(struct.unpack_from("<16Q", regs, 512 + 128 * e))
            t = struct.unpack_from("<Q", regs, 64 * 24 + 8 * e)[0]
            f = struct.unpack_from("<Q", regs, 64 * 25 + 8 * e)[0]
            for i, w in enumerate(compress(h, mw, t, f)):
                struct.pack_into("<Q", want, 64 * i + 8 * e, w)
        if got != bytes(want):
            bad += 1
    print("compression on random registers: %d calls, %d wrong (%d instructions run)" % (calls, bad, k.m.steps))
    # whole digests: the lane driver of Blake2b.hash256Lanes, in Python, against hashlib
    lens = [0, 1, 127, 128, 129, 1000, 255, 256, 257, 3, 0, 64, 384, 385, 2, 511, 512, 513, 7, 300, 870]
    msgs = [rng.randbytes(n) for n in lens]
    s0 = [IV[0] ^ 0x01010000 ^ 32] + IV[1:]
    regs = bytearray(26 * 64)
    cur, pos, nxt, out = [None] * 8, [0] * 8, 0, [None] * len(msgs)
    def start(e):
        for i, w in enumerate(s0):
            struct.pack_into("<Q", regs, 64 * i + 8 * e, w)
    for e in range(8):
        if nxt < len(msgs):
            cur[e], nxt = nxt, nxt + 1
            start(e)
    while any(c is not None for c in cur):
        for e in range(8):
            if cur[e] is None:
                continue
            msg, p = msgs[cur[e]], pos[e]
            take = min(128, len(msg) - p)
            regs[512 + 128 * e:512 + 128 * e + 128] = msg[p:p + take] + bytes(128 - take)
            struct.pack_into("<Q", regs, 64 * 24 + 8 * e, p + take)
            struct.pack_into("<Q", regs, 64 * 25 + 8 * e, M64 if len(msg) - p <= 128 else 0)
            pos[e] = p + take
        regs = bytearray(k.run(bytes(regs)))
        for e in range(8):
            if cur[e] is not None and pos[e] == len(msgs[cur[e]]):
                out[cur[e]] = b"".join(struct.pack("<Q", lane_words(regs, 0, e, 4)[i]) for i in range(4))
                pos[e] = 0
                if nxt < len(msgs):
                    cur[e], nxt = nxt, nxt + 1
                    start(e)
                else:
                    cur[e] = None
    wrong = sum(1 for msg, d in zip(msgs, out) if d != hashlib.blake2b(msg, digest_size=32).digest())
    print("BLAKE2b-256 by the routine on eight lanes: %d messages, %d differ from hashlib" % (len(msgs), wrong))
    print("distinct instructions run: %d" % len(k.m.seen))
    sys.exit(1 if bad or wrong else 0)

if __name__ == "__main__":
    main()
