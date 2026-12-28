#!/usr/bin/env python3
"""excl.py p k N x rho [limit] [workers] -- is there a Cameron-Liebler line class of PG(3,q) with parameter x and residue rho
(all n_P = rho mod q+1), invariant under the subgroup H = <g^N> of the Singer group, which is NOT invariant under C0 (q odd)?
Model as in pgm.solve (n_i = rho + (q+1) k_i, one equation per line pattern, k_0 = max), plus one constraint for every
C0-invariant class with this x and rho (found first by complete enumeration with N0 = 2(q+1)) saying that the solution differs
from it.  INFEASIBLE means: every H-invariant class with these x, rho is C0-invariant.  A solution, if found, is checked on all lines."""
import sys, time, numpy as np
from math import gcd
from ortools.sat.python import cp_model
from pgm import model, rows_for, solve, check_class
p, kk, N, x, rho = (int(a) for a in sys.argv[1:6]); limit = float(sys.argv[6]) if len(sys.argv) > 6 else 600.0
workers = int(sys.argv[7]) if len(sys.argv) > 7 else 1
q, K, Q, M, base = model(p, kk); N0 = 2 * (q + 1); assert M % N == 0 and N % N0 == 0 and q % 2 == 1
top = q * q + q + 1; npts = M
orb0 = np.arange(M) % N0; rows0 = rows_for(base, M, orb0, N0, N0)
st0, sols0 = solve(rows0, q, np.bincount(orb0, minlength=N0), x, 600.0, rhos=[rho]); assert st0 in ("OPTIMAL", "INFEASIBLE"), st0
known = [[(n - rho) // (q + 1) for n in s] for s in sols0]                     # k-vectors on Z/N0
if len(sys.argv) > 8 and sys.argv[8] == "droplast": known = known[:-1]            # test of the encoding: one class is then found
orb = np.arange(M) % N; sizes = np.bincount(orb, minlength=N); rows = rows_for(base, M, orb, N, N)
assert ((q + 1) * top * x - rho * npts) % (q + 1) == 0
mdl = cp_model.CpModel(); kmax = (top - rho) // (q + 1); k = [mdl.NewIntVar(0, kmax, f"k{i}") for i in range(N)]
for r in rows:
    cnt = {}
    for i in r: cnt[i] = cnt.get(i, 0) + 1
    y = mdl.NewBoolVar(""); mdl.Add(sum(c * k[i] for i, c in cnt.items()) == x - rho + q * y)
mdl.Add(sum(int(sizes[i]) * k[i] for i in range(N)) == ((q + 1) * top * x - rho * npts) // (q + 1))
if "nosymm" not in sys.argv:
    for i in range(1, N): mdl.Add(k[0] >= k[i])
for ks in known:                                                                # differ from every C0-invariant class
    bs = []
    for i in range(N):
        b = mdl.NewBoolVar(""); mdl.Add(k[i] != ks[i % N0]).OnlyEnforceIf(b); bs.append(b)
    mdl.AddBoolOr(bs)
sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = limit; sv.parameters.num_workers = workers
t0 = time.time(); st = sv.StatusName(sv.Solve(mdl))
print(f"q={q} |H|={M//N} N={N} x={x} rho={rho}: {len(rows)} line patterns, {len(known)} C0-invariant classes excluded: {st} ({time.time()-t0:.0f}s, {workers} worker(s))", flush=True)
if st in ("OPTIMAL", "FEASIBLE"):
    n = tuple(rho + (q + 1) * sv.Value(v) for v in k); print("   SOLUTION n =", n, " lines:", check_class(base, M, q, orb, n, x, N))
