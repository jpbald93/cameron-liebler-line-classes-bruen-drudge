#!/usr/bin/env python3
"""spanning.py p k [all] -- the Spanning Lemma for q = p^k odd.
Directions = L^*/F^* = {g^i : i = 0..q}, g a generator of L = F_{q^2};  P0 = even i (norm a square), P1 = odd i.
For A in P0, B in P1 the function h_{A,B} on directions:  h(v) = eta(mu) if v ~ s + mu t (s on A, t on B, mu in F^*), 0 at A, B.
Claim: for A != A' in P0 the 2 * (q+1)/2 functions h_{A,B}, h_{A',B} (B in P1) span the q-dimensional space of functions with sum 0.
The rank is computed modulo the prime 1000003 (a lower bound for the rational rank; the upper bound q is automatic).
By the rotations i -> i + 2 only the pairs (0, A') need to be tested; with 'all' every pair is tested."""
import sys, numpy as np
from gft import GFT
p, k = int(sys.argv[1]), int(sys.argv[2]); q = p ** k; Lf = GFT(p, 2 * k); Q = Lf.Q; exp, log = Lf.exp, Lf.log; P = 1000003
half = (q + 1) // 2
def Dlog(i, j):
    """eta( (g^i (g^j)^q - (g^i)^q g^j) / delta ),  delta = g^{(q+1)/2};  arrays allowed; 0 where the directions coincide"""
    a = exp[(i + q * j) % (Q - 1)]; b = exp[(q * i + j) % (Q - 1)]; d = Lf.sub(a, b); z = d == 0
    e = (log[np.where(z, 1, d)] - half) % (Q - 1); assert ((e % (q + 1) == 0) | z).all()
    return np.where(z, 0, 1 - 2 * ((e // (q + 1)) % 2))
V = np.arange(q + 1)
def h(A, B): return Dlog(np.full(q + 1, A), V) * Dlog(V, np.full(q + 1, B))
def rank_mod(Mx):
    Mx = Mx % P; r = 0; rows, cols = Mx.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if Mx[i, c]), None)
        if piv is None: continue
        Mx[[r, piv]] = Mx[[piv, r]]; Mx[r] = (Mx[r] * pow(int(Mx[r, c]), P - 2, P)) % P
        nz = np.nonzero(Mx[:, c])[0]; nz = nz[nz != r]
        Mx[nz] = (Mx[nz] - np.outer(Mx[nz, c], Mx[r])) % P; r += 1
    return r
H = {A: np.array([h(A, B) for B in range(1, q + 1, 2)], dtype=np.int64) for A in range(0, q + 1, 2)}
assert all((H[A].sum(axis=1) == 0).all() and rank_mod(H[A].copy()) == half for A in H)        # each V_A has dimension (q+1)/2
pairs = [(A, A2) for A in H for A2 in H if A < A2] if len(sys.argv) > 3 else [(0, A2) for A2 in H if A2]
bad = [(A, A2) for A, A2 in pairs if rank_mod(np.vstack([H[A], H[A2]])) != q]
print(f"q={q}: dim V_A = {half} for all A in P0; pairs tested: {len(pairs)}; pairs with rank < q: {len(bad)}", "PASS" if not bad else f"FAIL {bad[:5]}", flush=True)
