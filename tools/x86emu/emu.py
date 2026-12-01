#!/usr/bin/env python3
"""Runs x86-64 machine code that this Mac cannot execute (ADX, AVX-512) by interpreting objdump's own
disassembly of it.

The bytes are the ones leanc wrote; the decoding is objdump's (Apple's llvm-objdump, Intel syntax), so
an encoding leanc gets wrong shows up as a different instruction here, not as the one leanc meant; what
this file adds is only the meaning of each decoded instruction, for the few dozen that leanc's
kernels use. Anything else stops the run with an error rather than being guessed at.

    from emu import Machine
    m = Machine.from_binary("build/x", start, stop)  # disassembles [start, stop) of an ELF or Mach-O
    m.call(entry, rdi=..., rsi=..., rdx=...)         # runs until the matching `ret`

Memory is a sparse byte map; registers are Python ints; zmm registers are lists of eight 64-bit lanes;
k registers are ints. Flags: CF, OF, ZF, SF (PF and AF are not kept: nothing here reads them).
"""
import re
import subprocess

M64 = (1 << 64) - 1

GPR64 = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"] + ["r%d" % i for i in range(8, 16)]
SUB32 = {"eax": "rax", "ecx": "rcx", "edx": "rdx", "ebx": "rbx", "esp": "rsp", "ebp": "rbp", "esi": "rsi", "edi": "rdi"}
SUB32.update({"r%dd" % i: "r%d" % i for i in range(8, 16)})
SUB8 = {"al": "rax", "cl": "rcx", "dl": "rdx", "bl": "rbx"}

class EmuError(Exception):
    pass

def disassemble(path, start, stop):
    out = subprocess.run(["objdump", "-d", "--x86-asm-syntax=intel", "--no-show-raw-insn",
                          "--start-address=%#x" % start, "--stop-address=%#x" % stop, path],
                         capture_output=True, text=True, check=True).stdout
    code = {}
    order = []
    for line in out.splitlines():
        m = re.match(r"\s*([0-9a-f]+):\s+(\S+)(?:\s+(.*))?$", line)
        if not m:
            continue
        addr = int(m.group(1), 16)
        mnem = m.group(2)
        ops = (m.group(3) or "").split("#")[0].strip()
        code[addr] = (mnem, ops)
        order.append(addr)
    nxt = {a: b for a, b in zip(order, order[1:])}
    return code, nxt

def split_ops(s):
    parts, depth, cur = [], 0, ""
    for ch in s:
        if ch in "[{":
            depth += 1
        elif ch in "]}":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        parts.append(cur.strip())
    return parts

class Machine:
    def __init__(self, code, nxt, cpuid7_ebx=0, cpuid7_ecx=0, cpuid=None, xcr0=0xE7, stubs=None):
        """`cpuid` maps a leaf (subleaf 0) to its (eax, ebx, ecx, edx); leaf 0's eax is the highest basic
        leaf, and a leaf above it answers as that one does (Intel SDM, CPUID). Without it the processor has
        leaves 0 to 0xD, with cpuid7_ebx and cpuid7_ecx in leaf 7. `xcr0` is what xgetbv reads. `stubs` maps
        the address of a routine outside the code to the value a call to it leaves in rax."""
        self.code, self.nxt = code, nxt
        if cpuid is None:
            cpuid = {0: (0xD, 0, 0, 0), 7: (0, cpuid7_ebx, cpuid7_ecx, 0)}
        self.cpuid = cpuid
        self.xcr0 = xcr0
        self.stubs = stubs or {}
        self.r = {g: 0 for g in GPR64}
        self.z = [[0] * 8 for _ in range(32)]
        self.k = [0] * 8
        self.mem = {}
        self.f = {"CF": 0, "OF": 0, "ZF": 0, "SF": 0}
        self.steps = 0
        self.seen = set()

    @classmethod
    def from_binary(cls, path, start, stop, base=0x400000, **kw):
        """The instructions in [start, stop) (start must be an instruction's address), with the file's
        bytes in memory from `base` (leanc's x86-64 ELF and Mach-O both map the file from offset 0 at
        0x400000), so that constants addressed from rip are there."""
        code, nxt = disassemble(path, start, stop)
        m = cls(code, nxt, **kw)
        data = open(path, "rb").read()
        for i, byte in enumerate(data):
            if byte:
                m.mem[base + i] = byte
        return m

    # ---- memory
    def load(self, a, n):
        return sum(self.mem.get(a + i, 0) << (8 * i) for i in range(n))

    def store(self, a, n, v):
        for i in range(n):
            self.mem[a + i] = (v >> (8 * i)) & 0xFF

    # ---- operands
    def addr(self, s, here):
        m = re.search(r"\[(.*)\]", s)
        inner = m.group(1).replace(" ", "")
        total = 0
        for sign, term in re.findall(r"([+-]?)([^+-]+)", inner):
            if term == "rip":
                v = self.nxt[here]
            elif term in self.r:
                v = self.r[term]
            elif "*" in term:
                reg, sc = term.split("*")
                v = self.r[reg] * int(sc, 0)
            else:
                v = int(term, 0)
            total += -v if sign == "-" else v
        return total & M64

    @staticmethod
    def width(s):
        for name, n in (("zmmword", 64), ("ymmword", 32), ("xmmword", 16), ("qword", 8), ("dword", 4),
                        ("word", 2), ("byte", 1)):
            if s.startswith(name):
                return n
        raise EmuError("no width in " + s)

    def get(self, s, here, size=None):
        if s in self.r:
            return self.r[s]
        if s in SUB32:
            return self.r[SUB32[s]] & 0xFFFFFFFF
        if s in SUB8:
            return self.r[SUB8[s]] & 0xFF
        if "[" in s:
            return self.load(self.addr(s, here), size or self.width(s))
        return int(s, 0) & M64

    def put(self, s, v, here):
        if s in self.r:
            self.r[s] = v & M64
        elif s in SUB32:
            self.r[SUB32[s]] = v & 0xFFFFFFFF
        elif "[" in s:
            self.store(self.addr(s, here), self.width(s), v)
        else:
            raise EmuError("cannot write " + s)

    def bits(self, s):
        return 32 if s in SUB32 else 64

    # ---- vector operands
    def zreg(self, s):
        m = re.match(r"zmm(\d+)$", s)
        return int(m.group(1)) if m else None

    def zget(self, s, here):
        """Eight 64-bit lanes of a zmm register, of 64 bytes of memory, or of one qword broadcast."""
        n = self.zreg(s)
        if n is not None:
            return list(self.z[n])
        if "{1to8}" in s:
            v = self.load(self.addr(s, here), 8)
            return [v] * 8
        a = self.addr(s, here)
        return [self.load(a + 8 * i, 8) for i in range(8)]

    def zput(self, s, lanes, here):
        n = self.zreg(s)
        if n is not None:
            self.z[n] = [x & M64 for x in lanes]
        else:
            a = self.addr(s, here)
            for i in range(8):
                self.store(a + 8 * i, 8, lanes[i])

    # ---- flags
    def logic_flags(self, v, bits):
        self.f.update(CF=0, OF=0, ZF=int(v == 0), SF=(v >> (bits - 1)) & 1)

    def add_flags(self, a, b, c, bits):
        mask = (1 << bits) - 1
        s = a + b + c
        r = s & mask
        sa, sb, sr = a >> (bits - 1), b >> (bits - 1), r >> (bits - 1)
        self.f.update(CF=int(s > mask), OF=int(sa == sb and sr != sa), ZF=int(r == 0), SF=sr)
        return r

    def sub_flags(self, a, b, c, bits):
        mask = (1 << bits) - 1
        r = (a - b - c) & mask
        sa, sb, sr = a >> (bits - 1), b >> (bits - 1), r >> (bits - 1)
        self.f.update(CF=int(a < b + c), OF=int(sa != sb and sr != sa), ZF=int(r == 0), SF=sr)
        return r

    def cond(self, cc):
        f = self.f
        return {"e": f["ZF"], "z": f["ZF"], "ne": not f["ZF"], "nz": not f["ZF"], "b": f["CF"], "c": f["CF"],
                "ae": not f["CF"], "nb": not f["CF"], "a": not f["CF"] and not f["ZF"], "be": f["CF"] or f["ZF"],
                "l": f["SF"] != f["OF"], "ge": f["SF"] == f["OF"], "o": f["OF"], "no": not f["OF"]}[cc]

    # ---- running
    def push(self, v):
        self.r["rsp"] = (self.r["rsp"] - 8) & M64
        self.store(self.r["rsp"], 8, v)

    def pop(self):
        v = self.load(self.r["rsp"], 8)
        self.r["rsp"] = (self.r["rsp"] + 8) & M64
        return v

    def run(self, start, stop, max_steps=10_000_000):
        """From `start` until the next instruction to run is `stop` (code that is not a routine)."""
        self.r["rsp"] = 0x7FF000000000
        pc = start
        while pc != stop:
            if pc not in self.code:
                raise EmuError("no instruction at %#x" % pc)
            mnem, ops = self.code[pc]
            self.seen.add(pc)
            pc = self.step(pc, mnem, split_ops(ops))
            self.steps += 1
            if self.steps > max_steps:
                raise EmuError("too many steps")

    def call(self, entry, max_steps=10_000_000, **regs):
        self.r["rsp"] = 0x7FF000000000
        for k, v in regs.items():
            self.r[k] = v & M64
        self.push(0xDEAD0000)  # the return address: reaching it ends the run
        pc = entry
        while pc != 0xDEAD0000:
            if pc not in self.code:
                raise EmuError("no instruction at %#x" % pc)
            mnem, ops = self.code[pc]
            self.seen.add(pc)
            pc = self.step(pc, mnem, split_ops(ops))
            self.steps += 1
            if self.steps > max_steps:
                raise EmuError("too many steps")

    def step(self, here, mnem, o):
        nxt = self.nxt.get(here)
        r, f = self.r, self.f
        if mnem == "push":
            self.push(self.get(o[0], here, 8))
        elif mnem == "pop":
            self.put(o[0], self.pop(), here)
        elif mnem in ("mov", "movabs"):
            self.put(o[0], self.get(o[1], here, 8 if "[" not in o[1] else None), here)
        elif mnem == "lea":
            self.put(o[0], self.addr(o[1], here), here)
        elif mnem in ("add", "adc", "sub", "sbb", "cmp"):
            bits = self.bits(o[0]) if "[" not in o[0] else 8 * self.width(o[0])
            a, b = self.get(o[0], here), self.get(o[1], here) & ((1 << bits) - 1)
            if mnem in ("add", "adc"):
                v = self.add_flags(a, b, f["CF"] if mnem == "adc" else 0, bits)
            else:
                v = self.sub_flags(a, b, f["CF"] if mnem == "sbb" else 0, bits)
            if mnem != "cmp":
                self.put(o[0], v, here)
        elif mnem in ("xor", "and", "or", "test"):
            bits = self.bits(o[0])
            a, b = self.get(o[0], here), self.get(o[1], here) & ((1 << bits) - 1)
            v = {"xor": a ^ b, "and": a & b, "or": a | b, "test": a & b}[mnem]
            self.logic_flags(v, bits)
            if mnem != "test":
                self.put(o[0], v, here)
        elif mnem == "mul":
            p = r["rax"] * self.get(o[0], here, 8)
            r["rax"], r["rdx"] = p & M64, p >> 64
            f["CF"] = f["OF"] = int(r["rdx"] != 0)
        elif mnem == "imul" and len(o) == 2:
            p = self.get(o[0], here) * self.get(o[1], here, 8)
            self.put(o[0], p, here)
            f["CF"] = f["OF"] = 1  # (only the low half is used here)
        elif mnem == "mulx":
            p = r["rdx"] * self.get(o[2], here, 8)
            self.put(o[1], p & M64, here)
            self.put(o[0], p >> 64, here)
        elif mnem in ("adcx", "adox"):
            fl = "CF" if mnem == "adcx" else "OF"
            s = self.get(o[0], here) + self.get(o[1], here) + f[fl]
            self.put(o[0], s, here)
            f[fl] = int(s > M64)
        elif mnem.startswith("cmov"):
            if self.cond(mnem[4:]):
                self.put(o[0], self.get(o[1], here, 8), here)
        elif mnem == "jmp":
            return int(o[0].split()[0], 0)
        elif mnem.startswith("j"):
            return int(o[0].split()[0], 0) if self.cond(mnem[1:]) else nxt
        elif mnem == "ret":
            return self.pop()
        elif mnem == "cpuid":
            leaf, sub = r["rax"] & 0xFFFFFFFF, r["rcx"] & 0xFFFFFFFF
            top = self.cpuid.get(0, (0, 0, 0, 0))[0]
            if leaf > top and leaf < 0x80000000:
                leaf = top
            r["rax"], r["rbx"], r["rcx"], r["rdx"] = self.cpuid.get(leaf, (0, 0, 0, 0)) if sub == 0 or leaf != 7 else (0, 0, 0, 0)
        elif mnem == "xgetbv":
            if r["rcx"] & 0xFFFFFFFF:
                raise EmuError("%#x: xgetbv of a register other than XCR0" % here)
            r["rax"], r["rdx"] = self.xcr0 & 0xFFFFFFFF, self.xcr0 >> 32
        elif mnem == "bt":
            f["CF"] = (self.get(o[0], here) >> (self.get(o[1], here) % self.bits(o[0]))) & 1
        elif mnem in ("shl", "shr"):
            bits = self.bits(o[0])
            n = self.get(o[1], here) % bits
            v = self.get(o[0], here)
            v = (v << n if mnem == "shl" else v >> n) & ((1 << bits) - 1)
            self.put(o[0], v, here)
        elif mnem == "call":
            target = int(o[0].split()[0], 0)
            if target in self.code:
                self.push(nxt)
                return target
            if target not in self.stubs:
                raise EmuError("%#x: a call to %#x, which is not modelled" % (here, target))
            for g in GPR64:  # (a routine may leave anything in any register but rsp)
                if g != "rsp":
                    r[g] = 0xBADBADBADBAD0000 | len(g)
            r["rax"] = self.stubs[target] & M64
        elif mnem == "vzeroupper":
            pass
        elif not self.vector(here, mnem, o):
            raise EmuError("%#x: %s %s is not modelled" % (here, mnem, ", ".join(o)))
        return nxt

    # ---- AVX-512 on 64-bit lanes (EVEX.512, no masking unless noted)
    def vector(self, here, mnem, o):
        L = lambda s: self.zget(s, here)
        if mnem in ("vmovdqu64", "vmovdqa64", "vmovdqu8", "vmovdqu32"):
            self.zput(o[0], L(o[1]), here)
        elif mnem in ("vpaddq", "vpsubq", "vpxorq", "vpandq", "vporq", "vpandnq"):
            a, b = L(o[1]), L(o[2])
            fn = {"vpaddq": lambda x, y: x + y, "vpsubq": lambda x, y: x - y, "vpxorq": lambda x, y: x ^ y,
                  "vpandq": lambda x, y: x & y, "vporq": lambda x, y: x | y, "vpandnq": lambda x, y: ~x & y}[mnem]
            self.zput(o[0], [fn(x, y) & M64 for x, y in zip(a, b)], here)
        elif mnem in ("vprorq", "vprolq", "vpsrlq", "vpsllq", "vpsraq"):
            a, n = L(o[1]), int(o[2], 0) & 63 if mnem in ("vprorq", "vprolq") else int(o[2], 0)
            def one(x):
                if mnem == "vprorq":
                    return ((x >> n) | (x << (64 - n))) & M64 if n else x
                if mnem == "vprolq":
                    return ((x << n) | (x >> (64 - n))) & M64 if n else x
                if mnem == "vpsrlq":
                    return x >> n if n < 64 else 0
                if mnem == "vpsllq":
                    return (x << n) & M64 if n < 64 else 0
                s = x - (1 << 64) if x >> 63 else x
                return (s >> min(n, 63)) & M64
            self.zput(o[0], [one(x) for x in a], here)
        elif mnem in ("vpmadd52luq", "vpmadd52huq"):
            d, a, b = L(o[0]), L(o[1]), L(o[2])
            m52 = (1 << 52) - 1
            out = []
            for acc, x, y in zip(d, a, b):
                p = (x & m52) * (y & m52)
                out.append((acc + ((p & m52) if mnem == "vpmadd52luq" else (p >> 52))) & M64)
            self.zput(o[0], out, here)
        elif mnem == "vpbroadcastq":
            v = self.get(o[1], here, 8) if o[1] in self.r else self.load(self.addr(o[1], here), 8)
            self.zput(o[0], [v] * 8, here)
        elif mnem == "vpternlogq":
            a, b, c, imm = L(o[0]), L(o[1]), L(o[2]), int(o[3], 0)
            out = []
            for x, y, z in zip(a, b, c):
                v = 0
                for bit in range(64):
                    idx = ((x >> bit) & 1) << 2 | ((y >> bit) & 1) << 1 | ((z >> bit) & 1)
                    v |= ((imm >> idx) & 1) << bit
                out.append(v)
            self.zput(o[0], out, here)
        elif mnem in ("vpunpcklqdq", "vpunpckhqdq"):
            a, b = L(o[1]), L(o[2])
            hi = mnem == "vpunpckhqdq"
            out = []
            for q in range(4):
                out += [a[2 * q + hi], b[2 * q + hi]]
            self.zput(o[0], out, here)
        elif mnem == "vshufi64x2":
            a, b, sel = L(o[1]), L(o[2]), int(o[3], 0)
            out = []
            for q in range(4):
                src = a if q < 2 else b
                k = (sel >> (2 * q)) & 3
                out += src[2 * k:2 * k + 2]
            self.zput(o[0], out, here)
        elif mnem == "vpermt2q":
            # zmm_d = two-table permute of (d, c) by the indices in b: o = [d, idx, table2]
            d, idx, t2 = L(o[0]), L(o[1]), L(o[2])
            self.zput(o[0], [(t2 if i & 8 else d)[i & 7] for i in idx], here)
        elif mnem == "valignq":
            a, b, n = L(o[1]), L(o[2]), int(o[3], 0) & 7
            cat = b + a  # b is the low half
            self.zput(o[0], cat[n:n + 8], here)
        else:
            return False
        return True
