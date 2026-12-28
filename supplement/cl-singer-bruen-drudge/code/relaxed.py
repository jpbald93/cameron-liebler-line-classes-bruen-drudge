#!/usr/bin/env python3
"""relaxed.py p k [lo hi] -- test of the structure theory on a RELAXED system: only the lines tangent to two quadrics and the
total-count equation; no spread lines, no lines tangent to no quadric; k allowed in a wide range [lo, hi] (default -q .. 2q).
The theory predicts that even this system has only the Bruen-Drudge solutions (and complements)."""
import sys, time, collections, numpy as np
from ortools.sat.python import cp_model
from pgm import model, rows_for, residues
p, k_ = int(sys.argv[1]), int(sys.argv[2]); q, K, Q, M, base = model(p, k_); N = 2 * (q + 1); orb = np.arange(M) % N
lo = int(sys.argv[3]) if len(sys.argv) > 3 else -q; hi = int(sys.argv[4]) if len(sys.argv) > 4 else 2 * q
x = (q * q + 1) // 2; top = q * q + q + 1; npts = M; rows = rows_for(base, M, orb, N, N)
def ntang(r):
    c = collections.Counter(v % (q + 1) for v in r); return sum(1 for v in c.values() if v == 1)
T = [r for r in rows if ntang(r) == 2]; tot = 0; t0 = time.time(); out = []
for rho in range(q + 1):                                   # every residue, no modular filter
    if ((q + 1) * top * x - rho * npts) % (q + 1): continue
    mdl = cp_model.CpModel(); kk = [mdl.NewIntVar(lo, hi, "") for i in range(N)]
    for r in T:
        cnt = collections.Counter(r); y = mdl.NewBoolVar(""); mdl.Add(sum(c * kk[i] for i, c in cnt.items()) == x - rho + q * y)
    mdl.Add(sum((npts // N) * v for v in kk) == ((q + 1) * top * x - rho * npts) // (q + 1))
    for i in range(1, N): mdl.Add(kk[0] >= kk[i])
    sols = []
    class CB(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self): sols.append(tuple(self.Value(v) for v in kk))
    sv = cp_model.CpSolver(); sv.parameters.enumerate_all_solutions = True; sv.parameters.max_time_in_seconds = 240; sv.parameters.num_workers = 1
    st = sv.StatusName(sv.Solve(mdl, CB()))
    if sols or st != "INFEASIBLE":
        d = collections.Counter(tuple(sorted(collections.Counter(s).items())) for s in sols)
        out.append(f"   rho={rho}: {st}, {len(sols)} solutions; k-value distributions: " + "; ".join(f"{c} x {dict(v)}" for v, c in d.items()))
    tot += len(sols)
print(f"q={q}: {len(T)} two-tangent patterns, k in [{lo},{hi}], all residues: {tot} solutions with k_0 = max ({time.time()-t0:.0f}s)")
print("\n".join(out)[:1500])
