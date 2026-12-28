#!/usr/bin/env python3
"""gf.py -- small finite fields F_{p^k} with numpy tables.  Elements are integers 0..Q-1 (base-p digits = coordinates);
the prime field is {0,...,p-1}.  Used only for checks."""
import numpy as np, itertools
class GF:
    def __init__(self, p, k):
        self.p, self.k, self.Q = p, k, p ** k; Q = self.Q
        if k == 1:
            self.exp = None; g = next(g for g in range(2, p) if len({pow(g, e, p) for e in range(p - 1)}) == p - 1) if p > 2 else 1
            self.gen = g
        else:
            self.gen = p                                   # the element "x"
            for coeffs in itertools.product(range(p), repeat=k):       # x^k = sum coeffs[i] x^i
                if coeffs[0] == 0: continue
                if self._try(coeffs): break
            else: raise RuntimeError("no primitive polynomial")
        e = np.zeros(Q - 1, np.int64); lg = np.full(Q, -1, np.int64); v = 1
        for i in range(Q - 1): e[i] = v; lg[v] = i; v = self._mulx(v) if k > 1 else v * self.gen % p
        assert v == 1 and (lg[1:] >= 0).all()
        self.exp, self.log = e, lg
        self.eta = np.zeros(Q, np.int64); self.eta[1:] = np.where(lg[1:] % 2 == 0, 1, -1) if p > 2 else 1
    def _try(self, coeffs):
        self.red = coeffs; v = 1
        for i in range(1, self.Q):
            v = self._mulx(v)
            if v == 1: return i == self.Q - 1
        return False
    def _mulx(self, v):
        p, k = self.p, self.k; d = [(v // p ** i) % p for i in range(k)]; top = d[-1]; d = [0] + d[:-1]
        d = [(d[i] + top * self.red[i]) % p for i in range(k)]
        return sum(d[i] * p ** i for i in range(k))
    def add(self, a, b):
        a = np.asarray(a, np.int64); b = np.asarray(b, np.int64); p = self.p
        if self.k == 1: return (a + b) % p
        out = np.zeros(np.broadcast(a, b).shape, np.int64); m = 1
        for i in range(self.k): out += ((a // m) % p + (b // m) % p) % p * m; m *= p
        return out
    def neg(self, a):
        a = np.asarray(a, np.int64); p = self.p; out = np.zeros(a.shape, np.int64); m = 1
        for i in range(self.k): out += (-(a // m)) % p * m; m *= p
        return out
    def sub(self, a, b): return self.add(a, self.neg(b))
    def mul(self, a, b):
        a = np.asarray(a, np.int64); b = np.asarray(b, np.int64)
        if self.k == 1: return a * b % self.p
        z = (a == 0) | (b == 0); r = self.exp[(self.log[np.where(z, 1, a)] + self.log[np.where(z, 1, b)]) % (self.Q - 1)]
        return np.where(z, 0, r)
    def cube(self, a): return self.mul(a, self.mul(a, a))
    def embed(self, sub):
        """the elements of the subfield of size q0 = sub.Q, as a map: element of sub -> element of self, compatible with + and *"""
        q0 = sub.Q; n = (self.Q - 1) // (q0 - 1); g = int(self.exp[n])           # a generator of the subfield
        # find the isomorphism: sub.gen -> g^j with matching minimal relations; brute force over j coprime
        from math import gcd
        for j in range(1, q0):
            if gcd(j, q0 - 1) != 1: continue
            m = np.zeros(q0, np.int64); m[sub.exp] = self.exp[(n * j * np.arange(q0 - 1)) % (self.Q - 1)]
            a = np.arange(q0)
            if all(np.array_equal(m[sub.add(a, int(b))], self.add(m[a], int(m[b]))) for b in range(min(q0, 12))): return m
        raise RuntimeError("no embedding")
