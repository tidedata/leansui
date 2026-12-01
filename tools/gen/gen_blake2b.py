#!/usr/bin/env python3
"""Prints Blake2b's rounds written out: ten round functions (the schedule applied at generation
time), each a chain of single assignments over a 16-word structure, and `compress` calling them."""
SIGMA = [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]
G = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
     (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]
out = []
w = out.append
w("/-- Sixteen 64-bit words: the working vector, or a block's message words. -/")
w("structure Words where")
for i in range(16):
    w("  w%d : UInt64" % i)
w("  deriving Inhabited")
w("")
for r in range(10):
    s = SIGMA[r]
    w("/-- Round %d (and %d): the columns, then the diagonals, message words in schedule %d. -/" % (r, r + 10, r) if r < 2 else "/-- Round %d: the columns, then the diagonals. -/" % r)
    w("def round%d (v : Words) (m : Words) : Words :=" % r)
    cur = ["v.w%d" % i for i in range(16)]
    n = [0]
    def nv(i):
        n[0] += 1
        name = "a%d_%d" % (i, n[0])
        return name
    for k, (a, b, c, d) in enumerate(G):
        x, y = s[2 * k], s[2 * k + 1]
        def setv(i, expr):
            name = nv(i)
            w("  let %s := %s" % (name, expr))
            cur[i] = name
        setv(a, "%s + %s + m.w%d" % (cur[a], cur[b], x))
        setv(d, "rotr (%s ^^^ %s) 32" % (cur[d], cur[a]))
        setv(c, "%s + %s" % (cur[c], cur[d]))
        setv(b, "rotr (%s ^^^ %s) 24" % (cur[b], cur[c]))
        setv(a, "%s + %s + m.w%d" % (cur[a], cur[b], y))
        setv(d, "rotr (%s ^^^ %s) 16" % (cur[d], cur[a]))
        setv(c, "%s + %s" % (cur[c], cur[d]))
        setv(b, "rotr (%s ^^^ %s) 63" % (cur[b], cur[c]))
    w("  ⟨%s⟩" % ", ".join(cur))
    w("")
print("\n".join(out))
