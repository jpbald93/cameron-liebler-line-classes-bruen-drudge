#!/usr/bin/env python3
"""indep_bd.py p k -- independent re-implementation of the C0-invariant Cameron-Liebler
enumeration for PG(3,q) with q = p (k = 1) an odd prime.
LP branching is numerical (scipy.optimize.linprog); pruned branches carry no exact certificate, each
accepted solution is verified exactly over Q against an integer basis of ker(A).

Written from the definitions in the paper (Sections 3-4, 7), not from pgm.py / census.py:
  * own F_{q^4} (last monic irreducible degree-4 polynomial over F_q, a primitive
    element found by an order test; the shipped code uses the first primitive polynomial);
  * own PG(3,q): points = F_{q^4}*/F_q*, lines = Singer translates of the q^2+q+1 lines
    through the point <1>, each line built from {g^i + c g^j : c in F_q};
  * C0 = <g^{2(q+1)}>; point orbits = classes mod 2(q+1); line orbits by C0;
  * a C0-invariant class is a 0/1 vector z on the line orbits that lies in the row space
    of the point-line incidence matrix; the C0-invariant point weight c makes
    z = A^T c with A the point-orbit x line-orbit incidence matrix, so z lies in
    column space of A^T  <=>  Z z = 0 for a basis Z of ker(A);
  * all 0/1 solutions of Z z = 0 are enumerated by branching on fractional LP solutions
    (scipy.optimize.linprog, a different solver from the shipped CP-SAT model).

Output: pattern type counts (S/T/Y), number of lines, and every C0-invariant class:
its size, parameter x, and the distribution of n_P (number of class lines through a point).
Each accepted solution is verified exactly on the row space; n_P is computed from the
orbit-incidence counts.
"""
import sys, itertools, collections
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import sympy as sp

# ---------------- own finite field F_{p^k} ----------------
class FF:
    def __init__(self, p, k, mod):
        # mod = tuple (c_0,...,c_{k-1}): x^k = -(c_0 + c_1 x + ... + c_{k-1} x^{k-1})
        self.p, self.k, self.mod = p, k, mod
        self.Q = p ** k
        self.tab = {}
    def add(self, a, b):
        p, k = self.p, self.k
        r = 0; m = 1
        for _ in range(k):
            r += (((a // m) + (b // m)) % p) * m; m *= p
        return r
    def neg(self, a):
        p, k = self.p, self.k
        r = 0; m = 1
        for _ in range(k):
            r += ((-(a // m)) % p) * m; m *= p
        return r
    def sub(self, a, b): return self.add(a, self.neg(b))
    def digits(self, a):
        p, k = self.p, self.k
        d = []; 
        for _ in range(k): d.append(a % p); a //= p
        return d
    def mul(self, a, b):
        if a == 0 or b == 0: return 0
        key = (a, b)
        if key in self.tab: return self.tab[key]
        p, k, mod = self.p, self.k, self.mod
        da, db = self.digits(a), self.digits(b)
        t = [0] * (2 * k - 1)
        for i in range(k):
            for j in range(k): t[i + j] = (t[i + j] + da[i] * db[j]) % p
        for d in range(2 * k - 2, k - 1, -1):
            v = t[d] % p
            if v:
                t[d] = 0
                for i in range(k): t[d - k + i] = (t[d - k + i] - v * mod[i]) % p
        r = sum(t[i] * p ** i for i in range(k))
        self.tab[key] = r; self.tab[(b, a)] = r
        return r
    def pow(self, a, e):
        r = 1
        while e:
            if e & 1: r = self.mul(r, a)
            a = self.mul(a, a); e >>= 1
        return r

def poly_mod_mul(a, b, mod, p):
    d = len(mod) - 1
    t = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): t[i + j] = (t[i + j] + x * y) % p
    for i in range(len(t) - 1, d - 1, -1):
        v = t[i] % p
        if v:
            t[i] = 0
            for j in range(d): t[i - d + j] = (t[i - d + j] - v * mod[j]) % p
    return [x % p for x in t[:d]]

def poly_gcd(a, b, p):
    a = a[:]; b = b[:]
    while any(b):
        while b and b[-1] == 0: b.pop()
        while a and a[-1] == 0: a.pop()
        if not b: break
        # a mod b
        inv = pow(b[-1], p - 2, p)
        while len(a) >= len(b):
            c = a[-1] * inv % p
            sh = len(a) - len(b)
            for i in range(len(b)): a[sh + i] = (a[sh + i] - c * b[i]) % p
            while a and a[-1] == 0: a.pop()
        a, b = b, a
    return a

def find_irreducible(p, deg):
    """all monic irreducible polynomials of degree deg over F_p; returns the last one
    as lower coefficients (modtuple) and full list for reporting."""
    monos = [list(c) + [1] for c in itertools.product(range(p), repeat=deg)]
    irr = []
    for f in monos:
        if f[0] == 0: continue
        ok = True
        # x^{p^deg} == x mod f  and  gcd(x^{p^{deg/prime}} - x, f) == 1 for prime divisors
        def xpow(exp):
            r = [1] + [0] * deg
            b = [0, 1] + [0] * (deg - 1) if deg > 1 else [1 % p]
            e = exp
            while e:
                if e & 1: r = poly_mod_mul(r, b, f, p)
                b = poly_mod_mul(b, b, f, p); e >>= 1
            return r
        X = [0, 1] + [0] * (deg - 1) if deg > 1 else [1 % p]
        if xpow(p ** deg) != X[:deg]:
            ok = False
        if ok:
            # gcd(x^{p^d} - x, f) = 1 for d | deg, d < deg
            for d in range(1, deg):
                if deg % d == 0:
                    xd = xpow(p ** d)
                    diff = [(xd[i] - X[i]) % p for i in range(deg)]
                    g = poly_gcd(f[:], diff, p)
                    if len(g) > 1: ok = False; break
        if ok: irr.append(f)
    return irr

def build_field(p, k):
    irr = find_irreducible(p, k)
    f = irr[-1]                                   # the LAST irreducible polynomial
    F = FF(p, k, tuple(f[:-1]))
    Q = p ** k
    # primitive element: test orders
    m = Q - 1; fac = []
    t = m; r = 2
    while r * r <= t:
        if t % r == 0:
            fac.append(r)
            while t % r == 0: t //= r
        r += 1
    if t > 1: fac.append(t)
    g = None
    for cand in range(2, Q):
        if all(F.pow(cand, m // r) != 1 for r in fac):
            g = cand; break
    exp = [0] * (Q - 1); log = [-1] * Q; v = 1
    for i in range(Q - 1):
        exp[i] = v; log[v] = i; v = F.mul(v, g)
    assert v == 1 and all(x >= 0 for x in log[1:])
    return F, irr, f, g, exp, log

def main(p, k):
    if k != 1:
        raise SystemExit('indep_bd.py is written for prime q (k = 1): the embedding fq = list(range(q)) '
                         'of F_q into the polynomial-basis field is valid only for k = 1')
    q = p ** k
    F, irr, f, g, exp, log = build_field(p, 4 * k)
    Q = F.Q; M = (Q - 1) // (q - 1)
    assert M == (q + 1) * (q * q + 1)
    # F_q embedded: elements 0..q-1 (base p digits of length k in the low positions)
    fq = list(range(q))
    def addp(a, b): return F.add(a, b)
    def pt(logval): return logval % M
    def line_from_logs(i, j):     # point indices i, j (mod M) -> frozenset of point indices
        vi, vj = exp[i % (Q - 1)], exp[j % (Q - 1)]
        pts = {i % M, j % M}
        for c in fq:
            if c == 0: continue
            w = F.add(vi, F.mul(c, vj))
            if w: pts.add(log[w] % M)
        return frozenset(pts)
    # lines through point 0: span(1, w), w not in F_q
    seen = {}
    lines0 = []
    for e in range(1, Q - 1):
        if e % M == 0: continue        # w in F_q
        L = line_from_logs(0, e)
        if L not in seen:
            seen[L] = 1; lines0.append(L)
    assert len(lines0) == q * q + q + 1, (len(lines0), q * q + q + 1)
    # all lines: Singer translates
    all_lines = set()
    for L in lines0:
        for t in range(M):
            all_lines.add(frozenset((x + t) % M for x in L))
    Ltot = (q * q + 1) * (q * q + q + 1)
    assert len(all_lines) == Ltot, (len(all_lines), Ltot)
    s = 2 * (q + 1); N = s                       # C0 orbits on points: classes mod s
    assert M % s == 0 and (M // s) == (q * q + 1) // 2
    # C0 orbits of lines
    orbit_id = {}
    orbits = []
    for L in sorted(all_lines, key=lambda X: sorted(X)):
        if L in orbit_id: continue
        orb = set()
        for t in range(0, M, s):
            orb.add(frozenset((x + t) % M for x in L))
        oid = len(orbits); orbits.append(L)
        for H in orb: orbit_id[H] = oid
    Lorb = len(orbits)
    osize = (q * q + 1) // 2
    assert Lorb * osize == Ltot, (Lorb, osize, Ltot)
    # pattern types of all lines (direction = point orbit mod (q+1): each direction has two rays)
    def kind(L):
        c = collections.Counter(x % (q + 1) for x in L)
        nt = sum(1 for v in c.values() if v == 1)
        return 'S' if nt == q + 1 else ('T' if nt == 2 else ('Y' if nt == 0 else 'O'))
    kinds = collections.Counter(kind(L) for L in orbits)
    pats = set()
    for L in all_lines:
        pats.add(tuple(sorted(x % s for x in L)))
    def _pk(p):
        c = collections.Counter(x % (q + 1) for x in p); nt = sum(1 for v in c.values() if v == 1)
        return 'S' if nt == q + 1 else ('T' if nt == 2 else ('Y' if nt == 0 else 'O'))
    pat_kinds = collections.Counter(_pk(p) for p in pats)
    print(f"q={q} (p={p} k={k}) field poly (deg {4*k}, last irreducible): lower={f[:-1]}, generator {g}")
    print(f"  points M={M}, lines={Ltot}, C0 orbits: {N} point orbits, {Lorb} line orbits; line-orbit types: {dict(kinds)}; distinct patterns: {len(pats)} {dict(pat_kinds)}")
    # incidence matrix A: N x Lorb
    A = np.zeros((N, Lorb), dtype=object)
    for o, L in enumerate(orbits):
        cnt = collections.Counter(x % s for x in L)
        for i, v in cnt.items(): A[i, o] = int(v)
    A = A.astype(float)
    Aint = A.astype(int)
    # Z = basis of ker(A) (rows) : integer-ish via sympy exact
    Msym = sp.Matrix(Aint.tolist())
    ns = Msym.nullspace()
    Z = np.array([[float(x) for x in vec] for vec in ns], dtype=float) if ns else np.zeros((0, Lorb))
    print(f"  rank(A)={Msym.rank()} (expected {N}), dim ker(A)={len(ns)}")
    # LP branching enumeration of 0/1 vectors z with Z z = 0
    solutions = []
    import warnings
    warnings.filterwarnings('ignore')
    def lp_feasible(fixed):
        lo = np.zeros(Lorb); hi = np.ones(Lorb)
        for i, v in fixed.items(): lo[i] = hi[i] = v
        if Z.shape[0] == 0:
            # any z feasible
            return np.array([fixed.get(i, 0) for i in range(Lorb)], float)
        res = linprog(np.zeros(Lorb), A_eq=Z, b_eq=np.zeros(Z.shape[0]), bounds=list(zip(lo, hi)), method='highs')
        if res.status == 2:      # proven infeasible by the LP
            return None
        if not res.success:      # anything else is a solver failure, not infeasibility
            raise RuntimeError('LP failure status %s: %s' % (res.status, res.message))
        return res.x
    def rec(fixed):
        x = lp_feasible(fixed)
        if x is None: return
        free = [i for i in range(Lorb) if i not in fixed]
        if not free:
            sol = tuple(fixed[i] for i in range(Lorb))
            okexact = all(sum(sp.Rational(ns[j][i]) * sol[i] for i in range(Lorb)) == 0 for j in range(len(ns)))
            if okexact and sol not in solutions:
                solutions.append(sol)
            return
        frac = [(abs(x[i] - round(x[i])), i) for i in free]
        vmax = max(frac)
        if vmax[0] < 1e-7:
            sol = tuple(fixed.get(i, int(round(x[i]))) for i in range(Lorb))
            okexact = all(sum(sp.Rational(ns[j][i]) * sol[i] for i in range(Lorb)) == 0 for j in range(len(ns)))
            if okexact and sol not in solutions:
                solutions.append(sol)
            idx = free[0]
            rec({**fixed, idx: 1 - sol[idx]})
            rec({**fixed, idx: sol[idx]})
            return
        _, idx = vmax
        rec({**fixed, idx: 0})
        rec({**fixed, idx: 1})
    rec({})
    # summarise
    print(f"  0/1 solutions found: {len(solutions)}")
    import math
    dist = collections.Counter(); xcnt = collections.Counter()
    for sol in solutions:
        nlines = sum(sol[o] * osize for o in range(Lorb))
        x = sp.Rational(nlines, q * q + q + 1)
        # n_P on every point orbit
        ni = []
        for i in range(N):
            # class lines through a point of orbit i:
            val = sum(sol[o] * int(Aint[i, o]) * osize for o in range(Lorb))
            ni.append(sp.Rational(val, M // N))
        assert all(v.q == 1 for v in ni), ni
        ni = [int(v) for v in ni]
        # check n_P sums to (q+1)x per line: every line pattern sum = (q+1)x + q(q+1)chi
        # (by construction); also check x == sum over orbits / (q^2+q+1)(q+1)
        dist[(str(x), tuple(sorted(collections.Counter(ni).items())))] += 1
        xcnt[str(x)] += 1
    for (x, d), c in sorted(dist.items()):
        print(f"   count {c}: x={x}, n_P distribution {dict(d)}")
    print(f"   parameters: {dict(xcnt)}")
    return 0

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]))
