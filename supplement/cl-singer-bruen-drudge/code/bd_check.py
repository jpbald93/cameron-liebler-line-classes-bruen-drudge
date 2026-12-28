#!/usr/bin/env python3
"""bd_check.py p k -- the statements of the paper tested on every C0-invariant class found by the enumeration (q odd, small):
for each solution (a vector n on the 2(q+1) rays) compute u = q c, w = u + u o sigma, u^- = u - u o sigma and check
 (a) there are a direction o and a sign eps with u^-(z) = eps * eta(a_o(z)) on all rays              [Theorem 1.2(a), eq. (5)]
 (b) the line l(s,t), [s] on o, [t] in S1 (or S0 if o is in P1), is in the class iff eta(a_o(t)) = eps   [Lemma 5.3]
 (c) w = q delta_o  or  w = 2q/(q+1) - q delta_o                                                     [proof of Theorem 1.4]
 (d) every line l(s,t) has u-sum 0 or q, and sum over rays of u = q."""
import sys, numpy as np
from fractions import Fraction as Fr
from gft import GFT
from pgm import model, rows_for, solve
p, k = int(sys.argv[1]), int(sys.argv[2]); q, K, Q, M, base = model(p, k); exp, log = K.exp, K.log; N2 = 2 * (q + 1); eL = q * q + 1
orb = np.arange(M) % N2; sizes = np.bincount(orb, minlength=N2); x = (q * q + 1) // 2
st, sols = solve(rows_for(base, M, orb, N2, N2), q, sizes, x, 600); assert st == "OPTIMAL" and len(sols) == 4 * (q + 1)
def mul(a, b): return (a + b) % (Q - 1)
def add_log(a, b):
    v = int(K.add(int(exp[a % (Q - 1)]), int(exp[b % (Q - 1)]))); assert v; return int(log[v])
def ray(a): assert a % eL == 0; return (a // eL) % N2
def eta_F(a): assert a % M == 0; return 1 - 2 * ((a // M) % 2)
delta_log = (eL * (q + 1) // 2) % (Q - 1)
def det_log(a, b):
    v = int(K.sub(int(exp[(a + q * b) % (Q - 1)]), int(exp[(q * a + b) % (Q - 1)]))); return None if v == 0 else (int(log[v]) - delta_log) % (Q - 1)
sq = [(2 * M * j) % (Q - 1) for j in range((q - 1) // 2)]; zl = [eL * r for r in range(N2)]      # zl[r]: log of a vector on the ray r
cases = {"w = q delta_o": 0, "w = 2q/(q+1) - q delta_o": 0}; okall = True
for n in sols:
    u = [Fr(q * (int(v) - x), q * q + q) for v in n]; assert sum(u) == q
    um = [u[r] - u[(r + q + 1) % N2] for r in range(N2)]; w = [u[d] + u[d + q + 1] for d in range(q + 1)]
    zero = [d for d in range(q + 1) if um[d] == 0]; assert len(zero) == 1; o = zero[0]; zo = eL * o
    f = lambda r: 0 if det_log(zo, zl[r]) is None else eta_F(det_log(zo, zl[r]))
    r0 = next(r for r in range(N2) if f(r)); eps = um[r0] * f(r0); assert eps in (1, -1)
    a_ok = all(um[r] == eps * f(r) for r in range(N2))
    other = [r for r in range(N2) if (r - o) % 2 == 1]                                               # rays of the other norm class
    def E(s_, t_): return u[ray(s_)] + u[ray(t_)] + 2 * sum(u[ray(add_log(s_, mul(m, t_)))] for m in sq)
    b_ok = d_ok = True
    for s_ in (zl[o], zl[o + q + 1]):
        for r in other:
            val = E(s_, zl[r]); d_ok &= val in (0, q); b_ok &= (val == q) == (f(r) == eps)
    for r1 in range(o % 2, N2, 2):                                                                   # all lines l(s,t)
        for r in other[::3]: d_ok &= E(zl[r1], zl[r]) in (0, q)
    if w[o] == q and all(w[d] == 0 for d in range(q + 1) if d != o): cases["w = q delta_o"] += 1; c_ok = True
    elif all(w[d] == Fr(2 * q, q + 1) - (q if d == o else 0) for d in range(q + 1)): cases["w = 2q/(q+1) - q delta_o"] += 1; c_ok = True
    else: c_ok = False
    okall &= a_ok and b_ok and c_ok and d_ok
print(f"q={q}: {len(sols)} classes; (a),(b),(c),(d) hold for all of them: {'PASS' if okall else 'FAIL'};  {cases}")
