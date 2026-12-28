#!/usr/bin/env python3
"""yspan.py p k -- the direction sets Y(1,z) = { <gamma^-1 + gamma z> : gamma in mu_{q+1} }, z a non-square of L = F_{q^2}.
For the character psi_m of P(L) = L^*/F^* (psi_m(g^i) = zeta^(m i), zeta = exp(2 pi i/(q+1)))
        S(m; z) = sum over gamma of psi_m(gamma^-1 + gamma z).
Checks:  (a) for z a non-square every direction occurs 0 or 2 times;
         (b) for m != 0: sum over all z in L of |S(m;z)|^2 = 2(q+1)q^2 - (q+1)^2 [2m = 0 mod q+1]   (exact; the paper uses the case 2m != 0)
         (c) for every m other than 0 and (q+1)/2:  sum over non-squares z of |S(m;z)|^2 >= (q+1)^2   (the bound from Weil)
         (d) hence the indicator functions of the sets c*Y(1,z), P0, P1 span all functions on P(L): rank q+1 (checked directly
             for q <= 31)."""
import sys, numpy as np
from gft import GFT
p, k = int(sys.argv[1]), int(sys.argv[2]); q = p ** k; Lf = GFT(p, 2 * k); Q = Lf.Q; exp, log = Lf.exp, Lf.log; n = q + 1
gam = ((q - 1) * np.arange(n)) % (Q - 1)                       # logs of the elements of mu_{q+1}
tot = np.zeros(n); nons = np.zeros(n); a_ok = True; rows = []
for e in range(-1, Q - 1):                                      # e = -1: z = 0; else z = g^e
    if e < 0: d = (-gam) % n; cnt = np.bincount(d, minlength=n)
    else:
        v = Lf.add(exp[(-gam) % (Q - 1)], exp[(gam + e) % (Q - 1)]); nz = v != 0
        cnt = np.bincount(log[v[nz]] % n, minlength=n)
    S2 = np.abs(np.fft.fft(cnt)) ** 2; tot += S2
    if e >= 0 and e % 2 == 1:
        nons += S2; a_ok &= bool(set(cnt.tolist()) <= {0, 2} and (cnt == 2).sum() == n // 2)
        if q <= 31 and e < 2 * n: rows.append(cnt // 2)
pred = np.array([2 * n * q * q - n * n * (1 if (2 * m) % n == 0 else 0) for m in range(n)])
b_ok = bool(np.allclose(tot[1:], pred[1:], atol=1e-5 * q ** 3))       # m = 0 (the trivial character) is not covered by the identity
mid = [m for m in range(n) if (2 * m) % n]; c_min = float(nons[mid].min()); c_ok = c_min >= n * n - 1e-6
msg = f"q={q}: (a) {'ok' if a_ok else 'FAIL'}  (b) {'ok' if b_ok else 'FAIL'}  (c) min over m of the non-square sum = {c_min:.1f} >= (q+1)^2 = {n*n}: {'ok' if c_ok else 'FAIL'}"
if rows:
    R = np.array(rows); allr = [np.roll(r, s) for r in R for s in range(n)] + [np.arange(n) % 2 == 0, np.arange(n) % 2 == 1]
    rk = np.linalg.matrix_rank(np.array(allr, dtype=float)); msg += f"  (d) rank {rk} of {n}: {'ok' if rk == n else 'FAIL'}"
print(msg, "PASS" if a_ok and b_ok and c_ok else "FAIL", flush=True)
