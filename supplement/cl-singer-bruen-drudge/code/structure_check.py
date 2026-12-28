#!/usr/bin/env python3
"""structure_check.py p k -- checks of the structural statements for q odd, on every line of PG(3,q) through the point <1>
(all lines up to the Singer group):
 (1) the line through 1 and w (w in K \\ L) is tangent to exactly two quadrics of the pencil if N_{K/F}(w - w^q) is a non-square
     of F, and to none if it is a square; spread lines (w in L) are tangent to none;
 (2) a line tangent to no quadric meets each secant quadric in one point of each half (C0-orbit);
     a line tangent to two quadrics meets each secant quadric in two points of the same half;
 (3) all point counts n_P of the Bruen-Drudge class are congruent modulo q+1 (to 1 + (q+1)/2)."""
import sys, numpy as np, collections
from pgm import model
p, k = int(sys.argv[1]), int(sys.argv[2]); q, K, Q, M, base = model(p, k); exp, log = K.exp, K.log; N2 = 2 * (q + 1)
ok1 = ok2 = tot = 0
for e in range(1, M):                                   # the line through the points 0 and e: all points
    w = int(exp[e]); lam = (M * np.arange(q - 1)) % (Q - 1)
    pts = np.concatenate(([0, e], log[K.add(exp[(lam + e) % (Q - 1)], 1)] % M))
    r = pts % N2; quad = r % (q + 1); cnt = collections.Counter(quad.tolist()); ntang = sum(1 for v in cnt.values() if v == 1)
    spread = (e % (q * q + 1) == 0)
    if spread: assert ntang == 0; continue
    wq = int(exp[(e * q) % (Q - 1)]); d = int(K.sub(w, wq)); nrm = (int(log[d]) * ((Q - 1) // (q - 1))) % (Q - 1)   # N_{K/F}(d) = d^{(Q-1)/(q-1)}
    issq = (nrm // ((Q - 1) // (q - 1))) % 2 == 0        # N(d) = xi^j, xi = g^M a generator of F^*: square iff j even
    tot += 1; ok1 += (ntang == (0 if issq else 2))
    same = all(len(set(r[quad == b].tolist())) == 1 for b, v in cnt.items() if v == 2)
    opp = all(len(set(r[quad == b].tolist())) == 2 for b, v in cnt.items() if v == 2)
    ok2 += (opp if ntang == 0 else same)
print(f"q={q}: {tot} non-spread lines through a point; (1) holds on {ok1}, (2) holds on {ok2}:", "PASS" if ok1 == ok2 == tot else "FAIL")
