#!/usr/bin/env python3
"""parts.py p k which -- the C0 problem (q odd, x = (q^2+1)/2) with only part of the lines:
   which = T : lines tangent to two quadrics (transversals of an axis pair) and spread lines
   which = Y : lines tangent to no quadric and spread lines
   which = A : all lines.           Solutions are counted with the normalisation k_0 = max."""
import sys, time, collections, numpy as np
from pgm import model, rows_for, solve
p, k, which = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; limit = float(sys.argv[4]) if len(sys.argv) > 4 else 300.0
q, K, Q, M, base = model(p, k); N = 2 * (q + 1); orb = np.arange(M) % N; sizes = np.bincount(orb, minlength=N); x = (q * q + 1) // 2
rows = rows_for(base, M, orb, N, N)
def kind(r):
    c = collections.Counter(v % (q + 1) for v in r); nt = sum(1 for v in c.values() if v == 1)
    return "S" if nt == q + 1 else ("T" if nt == 2 else "Y")
kinds = collections.Counter(kind(r) for r in rows); sel = [r for r in rows if kind(r) in ("S", which) or which == "A"]
t = time.time(); st, sols = solve(sel, q, sizes, x, limit, symm=True, maxsol=20000)
vals = collections.Counter(tuple(sorted(collections.Counter(s).items())) for s in sols)
print(f"q={q} part {which}: patterns {dict(kinds)}, used {len(sel)}; {st}; {len(sols)} solutions with k_0 = max; {len(vals)} value distributions ({time.time()-t:.0f}s)")
for v, c in list(vals.items())[:6]: print("     ", c, "x", dict(v))
