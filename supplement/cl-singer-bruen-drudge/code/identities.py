#!/usr/bin/env python3
"""identities.py p k -- checks, in the actual model of PG(3,q) (q odd), of the identities used in the proof.
K = F_{q^4} = L + eps L.  A point <v> has the ray r(v) = log(v) mod 2(q+1) (its C0-orbit).  Random integer functions u on rays.
 (M)  nu(l + eps l') = l^2 - e l'^2 and the points of the transversal through <l>, <eps l'> lie on the rays of
      s = l^2, t = -e l'^2 and s + mu t (mu a non-zero square of F), the latter twice each;
 (T1) four-line identity: the transversals (s,t), (s,eta0 t), (eta0 s,t), (eta0 s,eta0 t) cover every ray twice;
 (T2) E(s,t) + E(eta0 s,t) = 2 sum_{mu in F} u(t + mu s) + u(s) + u(eta0 s)      [E = sum of u over the points of the line];
 (T3) E(s,t) - E(s,eta0 t) = u^-(t) + sum_{mu != 0} eta(mu) (w(dir(s + mu t)) + u^-(s + mu t)),  w = u + u o sigma, u^- = u - u o sigma;
 (T4) for u^- = eta(a_o(.)):  sum_{mu != 0} eta(mu) u^-(s + mu t) = -u^-(t) if s is not on o, (q-1) u^-(t) if s is on o;
 (B)  for the Bruen-Drudge class of the quadric o = direction of 1: weights q*c = q/2 on the rays of o, eta(a_o)/2 elsewhere,
      and every transversal has sum 0 or q."""
import sys, numpy as np
from gft import GFT
p, k = int(sys.argv[1]), int(sys.argv[2]); q = p ** k; K = GFT(p, 4 * k); Q = K.Q; exp, log = K.exp, K.log; N2 = 2 * (q + 1)
rng = np.random.default_rng(7); eL = q * q + 1                       # L^* = <g^eL>;  F^* = <g^M>, M = (q+1)(q^2+1)
M = (q + 1) * (q * q + 1); eps_log = (q * q + 1) // 2; e_log = (2 * eps_log) % (Q - 1)       # e = eps^2 in L, a non-square of L
def mul(a, b): return (a + b) % (Q - 1)                               # logs
def add_log(a, b):                                                    # log of g^a + g^b (assumed non-zero)
    v = int(K.add(int(exp[a % (Q - 1)]), int(exp[b % (Q - 1)]))); assert v; return int(log[v])
def neg_log(a): return (a + (Q - 1) // 2) % (Q - 1)
def rayp(a): return a % N2                                            # the C0-orbit of the point <g^a>
def ray(a):                                                           # the ray of the element g^a of L^*
    assert a % eL == 0; return (a // eL) % N2
def eta_F(a): assert a % M == 0; return 1 - 2 * ((a // M) % 2)        # quadratic character of an element of F^* given by its log
delta_log = (eL * (q + 1) // 2) % (Q - 1)                             # delta in L with delta^(q-1) = -1
def det_log(a, b):                                                    # log of (g^a (g^b)^q - (g^a)^q g^b)/delta in F, or None if 0
    x = int(K.sub(int(exp[(a + q * b) % (Q - 1)]), int(exp[(q * a + b) % (Q - 1)])))
    return None if x == 0 else (int(log[x]) - delta_log) % (Q - 1)
eta0_log = M                                                           # a non-square of F
sq = [(2 * M * j) % (Q - 1) for j in range((q - 1) // 2)]             # logs of the non-zero squares of F
okM = ok1 = ok2 = ok3 = ok4 = okB = tot = 0
ells = [eL * i for i in range(q + 1)]                                 # representatives l of the points of a = PG(L)
for trial in range(60):
    l, l2 = ells[rng.integers(q + 1)], ells[rng.integers(q + 1)]
    s = (2 * l) % (Q - 1); t = neg_log(mul(e_log, 2 * l2))            # s = l^2, t = -e l'^2
    # (M): the points l + lam eps l'
    pts = [l, mul(eps_log, l2)] + [add_log(l, mul(lam * M, mul(eps_log, l2))) for lam in range(q - 1)]
    rays_line = sorted(rayp(a) for a in pts)
    pred = sorted([ray(s), ray(t)] + 2 * [ray(add_log(s, mul(m, t))) for m in sq]); okM += rays_line == pred
    u = rng.integers(-5, 6, N2)
    def E(s_, t_): return int(u[ray(s_)] + u[ray(t_)] + 2 * sum(u[ray(add_log(s_, mul(m, t_)))] for m in sq))
    s2, t2 = mul(eta0_log, s), mul(eta0_log, t)
    ok1 += E(s, t) + E(s, t2) + E(s2, t) + E(s2, t2) == 2 * int(u.sum())
    allmu = [j * M for j in range(q - 1)]
    ok2 += E(s, t) + E(s2, t) == 2 * (int(u[ray(t)]) + sum(int(u[ray(add_log(t, mul(m, s)))]) for m in allmu)) + int(u[ray(s)] + u[ray(s2)])
    um = lambda a: int(u[ray(a)] - u[ray(mul(eta0_log, a))]); w = lambda a: int(u[ray(a)] + u[ray(mul(eta0_log, a))])
    ok3 += E(s, t) - E(s, t2) == um(t) + sum(eta_F(m) * (w(add_log(s, mul(m, t))) + um(add_log(s, mul(m, t)))) for m in allmu)
    # (T4) with o = direction of g^(eL*o_i)
    for o in (ells[rng.integers(0, q + 1, 1)[0] // 2 * 2 % (q + 1)], s):          # a direction in P0 (even index), and the direction of s itself
        ao = lambda a: det_log(o, a); f = lambda a: 0 if ao(a) is None else eta_F(ao(a))
        lhs = sum(eta_F(m) * f(add_log(s, mul(m, t))) for m in allmu)
        ok4 += lhs == ((q - 1) * f(t) if ao(s) is None else -f(t)); tot += 1
    # (B) Bruen-Drudge weights for o = direction of 1
    f1 = lambda a: 0 if det_log(0, a) is None else eta_F(det_log(0, a))
    val = lambda a: q if det_log(0, a) is None else f1(a)             # 2 q c on the ray of a
    tw = val(s) + val(t) + 2 * sum(val(add_log(s, mul(m, t))) for m in sq); okB += tw in (0, 2 * q)
print(f"q={q}: (M) {okM}/60  (T1) {ok1}/60  (T2) {ok2}/60  (T3) {ok3}/60  (T4) {ok4}/{tot}  (B) {okB}/60:",
      "PASS" if okM == ok1 == ok2 == ok3 == okB == 60 and ok4 == tot else "FAIL")
