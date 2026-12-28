#!/usr/bin/env python3
"""jlines.py p k -- the lines m(l,l') = { <alpha l + alpha^q eps l'> : alpha in L^* } (q odd), tested in the model of PG(3,q).
 (1) m(l,l') is a line of PG(3,q);
 (2) with s = l^2, t = -e l'^2 its point with parameter alpha lies on the ray [alpha^2 s + alpha^(2q) t], whose direction is
     <gamma^-1 s + gamma t>, gamma = alpha^(q-1);
 (3) every direction carries 0 or 2 points of the line, and two points on one direction lie on its two different rays;
 (4) on every class found by the enumeration: sum over the directions Y of the line of w equals q [o in Y] for all these lines
     and the two kinds of spread lines, or q (1 - [o in Y]) for all of them."""
import sys, numpy as np, collections
from fractions import Fraction as Fr
from gft import GFT
from pgm import model, rows_for, solve
p, k = int(sys.argv[1]), int(sys.argv[2]); q, K, Q, M, base = model(p, k); exp, log = K.exp, K.log; N2 = 2 * (q + 1); eL = q * q + 1
eps_log = (q * q + 1) // 2; e_log = (2 * eps_log) % (Q - 1); half = (Q - 1) // 2
def add_log(a, b):
    v = int(K.add(int(exp[a % (Q - 1)]), int(exp[b % (Q - 1)]))); return None if v == 0 else int(log[v])
def ray(a): assert a % eL == 0; return (a // eL) % N2
rng = np.random.default_rng(3); ok1 = ok2 = ok3 = 0; trials = 40
for _ in range(trials):
    i, i2 = int(rng.integers(q + 1)), int(rng.integers(q + 1)); l, l2 = eL * i, eL * i2
    s = (2 * l) % (Q - 1); t = (e_log + 2 * l2 + half) % (Q - 1)                       # s = l^2, t = -e l'^2
    pts = []; rays = []; pred = []
    for a in range(q + 1):                                                           # alpha = g_L^a, a = 0..q (L^*/F^*)
        al = eL * a; P = add_log(al + l, q * al + eps_log + l2); assert P is not None
        pts.append(P % M); rays.append(P % N2); pred.append(ray(add_log(2 * al + s, 2 * q * al + t)))
    ok2 += rays == pred
    P1, P2 = pts[0], pts[1]; line = {P1, P2} | {add_log(P1, P2 + M * j) % M for j in range(q - 1)}     # the line through two of the points
    ok1 += (set(pts) == line and len(set(pts)) == q + 1)
    byd = collections.defaultdict(list)
    for r in rays: byd[r % (q + 1)].append(r)
    ok3 += (len(byd) == (q + 1) // 2 and all(len(v) == 2 and v[0] != v[1] for v in byd.values()))
print(f"q={q}: (1) line {ok1}/{trials}  (2) rays {ok2}/{trials}  (3) no tangent quadric, opposite rays {ok3}/{trials}", end="  ")
# (4) on the classes found
orb = np.arange(M) % N2; sizes = np.bincount(orb, minlength=N2); x = (q * q + 1) // 2
if q <= 11:
    st, sols = solve(rows_for(base, M, orb, N2, N2), q, sizes, x, 900); assert st == "OPTIMAL" and len(sols) == 4 * (q + 1)
    zl = [eL * r for r in range(N2)]; mu = [eL * (q - 1) * j for j in range(q + 1)]
    Ys = [frozenset(range(0, q + 1, 2)), frozenset(range(1, q + 1, 2))]              # the two kinds of spread lines: P0 and P1
    for rs in range(N2):
        for rt in range(rs + 1, N2, 2):                                              # s/t a non-square
            Ys.append(frozenset(ray(add_log(zl[rs] - g, zl[rt] + g)) % (q + 1) for g in mu))
    Ys = list(set(Ys)); assert all(len(Y) == (q + 1) // 2 for Y in Ys); good = 0; kinds = collections.Counter()
    for n in sols:
        u = [Fr(q * (int(v) - x), q * q + q) for v in n]; w = [u[d] + u[d + q + 1] for d in range(q + 1)]
        o = next(d for d in range(q + 1) if u[d] == u[d + q + 1])
        sums = [sum(w[d] for d in Y) for Y in Ys]
        A = all(sm == (q if o in Y else 0) for sm, Y in zip(sums, Ys)); B = all(sm == (0 if o in Y else q) for sm, Y in zip(sums, Ys))
        good += (A or B); kinds["sum = q[o in Y]" if A else "sum = q(1-[o in Y])" if B else "neither"] += 1
    print(f"(4) {good}/{len(sols)} classes, {len(Ys)} direction sets: {dict(kinds)}", "PASS" if good == len(sols) and ok1 == ok2 == ok3 == trials else "FAIL")
else:
    print("PASS" if ok1 == ok2 == ok3 == trials else "FAIL")
