#!/usr/bin/env python3
"""Exact recomputation of the Remark 6.4 numbers for q=3 and q=5 (in Z[zeta_{q+1}],
reduced by the cyclotomic polynomial): min over the characters psi != 1, eta_L of
sum_{z non-square} |S(z)|^2, compared with the Lemma 6.2 bound (q+1)^2."""
import sympy as sp, itertools
from fractions import Fraction

def exact_min(q, p):     # p prime, q = p (q=3,5)
    n = q + 1
    F = sp.GF(p) if False else None
    # F_q arithmetic mod p (q prime)
    def add(a, b): return (a + b) % p
    def mul(a, b): return (a * b) % p
    def pw(a, e): return pow(a, e, p)
    # Z_{q+1} labels via a generator of F_{q^2}*: we need L* / F*.  For prime q:
    # represent L = F_{q^2} as pairs (a,b) with u^2 = nr (a non-square of F_q),
    # find a primitive element g of L*, logs mod q^2-1; the characters psi_m of
    # L*/F* are indexed by m = 1..q (m=0 trivial, m=(q+1)/2 = eta_L), psi_m(g^i)=zeta^{m i}.
    nr = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    def lmul(x, y):
        a, b = x; c, d = y
        return ((a * c + b * d * nr) % p, (a * d + b * c) % p)
    def ladd(x, y): return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)
    # find generator g of L*
    order = q * q - 1
    fac = sp.factorint(order)
    g = None
    elems = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    for x in elems:
        if all(sp.Integer(0) for _ in []) and all(ln := None for _ in []) : pass
        ok = True
        for r in fac:
            e = order // r
            y = (1, 0)
            b = x; ee = e
            while ee:
                if ee & 1: y = lmul(y, b)
                b = lmul(b, b); ee >>= 1
            if y == (1, 0): ok = False; break
        if ok: g = x; break
    log = {}; v = (1, 0)
    for i in range(order):
        log[v] = i; v = lmul(v, g)
    # U = norm-one group: {gamma: gamma^{q+1} = 1}; in our coding norm(a+bu) = a^2 - nr b^2? use gamma = g^{q-1}^i
    # precompute g^{k(q-1)} directly by repeated multiplication
    step = (1, 0)
    for _ in range(q - 1): step = lmul(step, g)
    U = []; v = (1, 0)
    for i in range(q + 1): U.append(v); v = lmul(v, step)
    # non-squares of L: z = g^e with e odd (and nonzero)
    nons = [e for e in range(1, order) if e % 2 == 1]
    def fexp(e):
        x = (1, 0); b = g
        while e:
            if e & 1: x = lmul(x, b)
            b = lmul(b, b); e >>= 1
        return x
    zs = [fexp(e) for e in nons]
    Z = sp.symbols('Z')
    Phi = sp.Poly(sp.cyclotomic_poly(n, Z), Z)
    mins = []
    for m in range(1, n):
        if 2 * m % n == 0:   # eta_L
            continue
        tot = 0
        for z in zs:
            # S = sum_{gamma in U} psi(gamma^{-1} + gamma z)
            exps = []
            for gam in U:
                gi = fexp((order - log[gam]) % order)      # gamma^{-1}
                gz = lmul(gam, z)
                val = ladd(gi, gz)
                assert val != (0, 0)
                exps.append((m * log[val]) % n)
            # |S|^2 = sum_{a,b} zeta^{a-b}
            counts = {}
            for a in exps:
                for b in exps:
                    counts[(a - b) % n] = counts.get((a - b) % n, 0) + 1
            # reduce mod cyclotomic polynomial: sum counts[j] Z^j  mod Phi_n
            poly = sp.Poly({j: c for j, c in counts.items() if c}, Z)
            rem = sp.rem(poly, Phi, Z) if poly.degree() >= Phi.degree() else poly
            coeffs = rem.all_coeffs() if rem != 0 else [0]
            # must be a constant (otherwise the sum has a non-rational part)
            assert len(coeffs) == 1, (m, rem)
            tot += int(rem.as_expr())
        mins.append((m, tot))
    print(f'q={q}: min over m != 0,(q+1)/2 of sum over non-squares = {min(t for _, t in mins)}; '
          f'values {[t for _, t in mins]}; Lemma 6.2 bound (q+1)^2 = {n*n}')

exact_min(3, 3)
exact_min(5, 5)
