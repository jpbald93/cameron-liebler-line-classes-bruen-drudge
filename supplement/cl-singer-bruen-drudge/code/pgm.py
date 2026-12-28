#!/usr/bin/env python3
"""pgm.py -- PG(3,q) in the Singer model, and an exact solver for Cameron-Liebler line classes invariant under a group H.
Points = Z/M, M = (q^4-1)/(q-1) (point i = <g^i>, g a generator of K = F_{q^4}); lines = translates of q+1 base lines.
A class invariant under H (point orbits O_1..O_N) is given by its parameter x and the integers n_i = number of class lines
through a point of O_i:  for every line l,   sum_{P on l} n_P = (q+1) x + q(q+1) [l in the class].
(This is sum_{P on l} c(P) in {0,1} for the weights c(P) = (n_P - x)/(q^2+q); the weights of a class are unique.)"""
import sys, time, numpy as np
from math import gcd, comb
from gft import GFT

def model(p, k):
    q = p ** k; K = GFT(p, 4 * k); Q = K.Q; M = (Q - 1) // (q - 1); exp, log = K.exp, K.log
    seen = np.zeros(M, bool); seen[0] = True; canon = set(); lam = (M * np.arange(q - 1)) % (Q - 1)
    for e in range(1, M):
        if seen[e]: continue
        pts = log[K.add(exp[(lam + e) % (Q - 1)], 1)] % M            # the points g^e + lambda, lambda in F_q^*
        S = np.concatenate(([0, e], pts)); seen[S] = True
        canon.add(min(tuple(sorted(((S - s) % M).tolist())) for s in S))
    base = [np.array(c) for c in sorted(canon)]
    assert len(base) == q + 1 and all(len(set(b.tolist())) == q + 1 for b in base), len(base)
    return q, K, Q, M, base

def rows_for(base, M, orb, N, period):
    """the distinct point-orbit patterns of the lines base[j] + t, t in [0, period): list of sorted tuples of orbit ids"""
    rows = set()
    for b in base:
        O = np.sort(orb[(b[None, :] + np.arange(period)[:, None]) % M], axis=1)
        rows.update(map(tuple, np.unique(O, axis=0).tolist()))
    return sorted(rows)

def gm_ok(q, x, n):                    # the modular equality of Gavrilyuk and Metsch for the number n of class lines on a point
    return (comb(x, 2) + n * (n - x)) % (q + 1) == 0

def residues(q, x, usemod=True):
    """the possible common residues rho of the numbers n_P modulo q+1 (all n_P are congruent: n_P + m_pi = x mod q+1 for
    every incident point-plane pair); with usemod only those allowed by the modular equality"""
    return [r for r in range(q + 1) if (not usemod) or gm_ok(q, x, r)]

def solve(rows, q, sizes, x, limit=600.0, maxsol=5000, usemod=True, workers=1, symm=False, quad=False, rhos=None):
    """all vectors n for the given parameter x.  Writes n_i = rho + (q+1) k_i, 0 <= k_i <= q:
    sum over a line of k = x - rho + q [line in class].
    symm: only solutions with k_0 = max k (for groups normalised by a group that permutes the orbits cyclically);
    quad: adds the (redundant) identity  sum_P c(P)^2 = x (q^2+q+1-x)/(q^2+q).   Returns (status, solutions)."""
    from ortools.sat.python import cp_model
    N = len(sizes); top = q * q + q + 1; sols = []; status = "INFEASIBLE"; npts = int(sum(sizes))
    for rho in (residues(q, x, usemod) if rhos is None else rhos):
        if ((q + 1) * top * x - rho * npts) % (q + 1): continue
        mdl = cp_model.CpModel(); kmax = (top - rho) // (q + 1); k = [mdl.NewIntVar(0, kmax, f"k{i}") for i in range(N)]
        for r in rows:
            cnt = {}
            for i in r: cnt[i] = cnt.get(i, 0) + 1
            y = mdl.NewBoolVar(""); mdl.Add(sum(c * k[i] for i, c in cnt.items()) == x - rho + q * y)
        mdl.Add(sum(int(sizes[i]) * k[i] for i in range(N)) == ((q + 1) * top * x - rho * npts) // (q + 1))
        if symm:
            for i in range(1, N): mdl.Add(k[0] >= k[i])
        if quad:
            sq = [mdl.NewIntVar(0, kmax * kmax, "") for i in range(N)]
            for i in range(N): mdl.AddMultiplicationEquality(sq[i], [k[i], k[i]])
            mdl.Add(sum(int(sizes[i]) * ((q + 1) ** 2 * sq[i] - 2 * (q + 1) * (x - rho) * k[i]) for i in range(N))
                    == q * (q + 1) * x * (top - x) - npts * (x - rho) ** 2)
        class CB(cp_model.CpSolverSolutionCallback):
            def on_solution_callback(self):
                sols.append(tuple(rho + (q + 1) * self.Value(v) for v in k))
                if len(sols) >= maxsol: self.StopSearch()
        sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = limit; sv.parameters.num_workers = workers
        if workers == 1: sv.parameters.enumerate_all_solutions = True
        st = sv.StatusName(sv.Solve(mdl, CB()))
        if st in ("UNKNOWN", "FEASIBLE"): status = "UNFINISHED"
        elif st == "OPTIMAL" and status != "UNFINISHED": status = "OPTIMAL"
    return status, sols

def check_class(base, M, q, orb, nvec, x, period):
    """independent check of a solution on every translate (no reduction to patterns): returns the number of class lines"""
    tot = 0; w = np.asarray(nvec, np.int64)
    for b in base:
        s = w[orb[(b[None, :] + np.arange(period)[:, None]) % M]].sum(axis=1) - (q + 1) * x
        assert set(np.unique(s).tolist()) <= {0, q * (q + 1)}, "not a class"
        tot += int((s > 0).sum())
    return tot
