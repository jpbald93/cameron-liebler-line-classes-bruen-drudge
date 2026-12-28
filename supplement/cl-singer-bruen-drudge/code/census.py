#!/usr/bin/env python3
"""census.py p k N [limit] [symm] [nomod] [quad] [rho=r] [xonly=x] -- Cameron-Liebler line classes of PG(3,q) invariant under the subgroup H = <g^N> of the
Singer group (N divides M = (q+1)(q^2+1); |H| = M/N; point orbits = residues mod N).
The regular spread is one Singer orbit; H has gcd(N, q^2+1) orbits on it, of equal size, and a class with parameter x contains
exactly x lines of every spread, so x is a multiple of (q^2+1)/gcd(N, q^2+1).  All such x in [1, (q^2+1)/2] are searched."""
import sys, time, collections, numpy as np
from math import gcd
from pgm import model, rows_for, solve, gm_ok, check_class
p, k, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); limit = float(sys.argv[4]) if len(sys.argv) > 4 else 600.0
opts = sys.argv[5:]; usemod = "nomod" not in opts; symm = "symm" in opts; quad = "quad" in opts; t0 = time.time()
rhos = next(([int(o[4:])] for o in opts if o.startswith("rho=")), None)
xonly = next((int(o[6:]) for o in opts if o.startswith("xonly=")), None)        # optional: search one parameter only
q, K, Q, M, base = model(p, k); assert M % N == 0; orb = np.arange(M) % N; sizes = np.bincount(orb, minlength=N)
rows = rows_for(base, M, orb, N, N); step = (q * q + 1) // gcd(N, q * q + 1); t1 = time.time()
print(f"q={q} |H|={M//N} N={N}: {len(rows)} line patterns, x = multiple of {step}  (setup {t1-t0:.0f}s){'' if usemod else '  [no modular filter]'}{'  [k_0 = max]' if symm else ''}{'  [quadratic identity]' if quad else ''}{'  [only residue %d]' % rhos[0] if rhos else ''}", flush=True)
for x in range(step, (q * q + 1) // 2 + 1, step):
    if xonly is not None and x != xonly: continue
    if usemod and not any(gm_ok(q, x, v) for v in range(q + 1)): print(f"   x={x}: excluded by the modular equality", flush=True); continue
    t2 = time.time(); st, sols = solve(rows, q, sizes, x, limit, usemod=usemod, symm=symm, quad=quad, rhos=rhos)
    kinds = collections.Counter(tuple(sorted(collections.Counter(s).items())) for s in sols)
    for s in sols: assert check_class(base, M, q, orb, s, x, N) * 1 >= 0
    print(f"   x={x}: {st}, {len(sols)} solutions ({time.time()-t2:.0f}s)" + "".join(f"\n      {c} with (n: number of orbits) = {dict(kd)}" for kd, c in kinds.items()), flush=True)
