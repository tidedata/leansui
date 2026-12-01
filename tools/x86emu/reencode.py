#!/usr/bin/env python3
"""Second opinion on leanc's x86-64 encodings: takes objdump's disassembly of a range of a leanc binary,
has clang's assembler encode the same instructions again, and compares the bytes one instruction at a
time. Branches and rip-relative operands (whose bytes depend on where they are) are skipped; so are
instructions whose bytes differ only by an equally valid choice (reported separately, with both).

    tools/x86emu/reencode.py BINARY START STOP

START and STOP are addresses (hex) of instructions, e.g. a kernel's entry and its `ret`'s end.
"""
import os
import re
import subprocess
import sys
import tempfile

def main():
    path, start, stop = sys.argv[1], int(sys.argv[2], 16), int(sys.argv[3], 16)
    dis = subprocess.run(["objdump", "-d", "--x86-asm-syntax=intel", "--start-address=%#x" % start,
                          "--stop-address=%#x" % stop, path], capture_output=True, text=True).stdout
    items = []
    for line in dis.splitlines():
        m = re.match(r"\s*([0-9a-f]+):\s*([0-9a-f ]+?)\s*\t(.*)$", line)
        if not m:
            continue
        raw = bytes.fromhex(m.group(2).replace(" ", ""))
        text = m.group(3).split("#")[0].strip().replace("\t", " ")
        if not text or re.match(r"j|call|ret", text) or "rip" in text or "<unknown>" in text:
            continue
        items.append((int(m.group(1), 16), raw, text))
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, "x.s")
        with open(src, "w") as f:
            f.write(".intel_syntax noprefix\n")
            for i, (_, _, text) in enumerate(items):
                f.write("L%d: %s\n" % (i, text))
        obj = os.path.join(d, "x.o")
        r = subprocess.run(["clang", "-c", "-arch", "x86_64", "-o", obj, src], capture_output=True, text=True)
        if r.returncode:
            sys.exit(r.stderr)
        back = subprocess.run(["objdump", "-d", "--x86-asm-syntax=intel", obj], capture_output=True, text=True).stdout
    again = []
    for line in back.splitlines():
        m = re.match(r"\s*([0-9a-f]+):\s*([0-9a-f ]+?)\s*\t", line)
        if m:
            again.append(bytes.fromhex(m.group(2).replace(" ", "")))
    if len(again) != len(items):
        sys.exit("clang gave %d instructions for %d" % (len(again), len(items)))
    same = differ = 0
    kinds = {}
    for (addr, raw, text), b in zip(items, again):
        if raw == b:
            same += 1
        else:
            differ += 1
            kinds.setdefault(text.split()[0], []).append((addr, raw.hex(" "), b.hex(" "), text))
    # (the text clang was given is objdump's reading of leanc's bytes, so a difference is another encoding
    # of the same instruction: for leanc, always a 32-bit displacement where clang picks a shorter one)
    print("%d instructions: %d encoded as clang encodes them, %d as the same instruction in other bytes" %
          (len(items), same, differ))
    for k, v in kinds.items():
        addr, a, b, text = v[0]
        print("  %s x%d, e.g. %#x %s: leanc %s, clang %s" % (k, len(v), addr, text, a, b))

if __name__ == "__main__":
    main()
