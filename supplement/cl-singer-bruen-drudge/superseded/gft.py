#!/usr/bin/env python3
"""gft.py -- F_{p^n} with tables built by the C helper gftab (same element coding and interface as gf.GF)."""
import os, subprocess, numpy as np
from gf import GF
HERE = os.path.dirname(os.path.abspath(__file__))
class GFT(GF):
    def __init__(self, p, n):
        self.p, self.k, self.Q = p, n, p ** n; f = os.path.join(HERE, "tab", f"exp_{p}_{n}.bin")
        os.makedirs(os.path.join(HERE, "tab"), exist_ok=True)
        if not os.path.exists(f): subprocess.run([os.path.join(HERE, "gftab"), str(p), str(n), f], check=True, stdout=subprocess.DEVNULL)
        e = np.fromfile(f, np.int32).astype(np.int64); assert len(e) == self.Q - 1 and e[0] == 1 and e[1] == p
        lg = np.full(self.Q, -1, np.int64); lg[e] = np.arange(self.Q - 1); assert (lg[1:] >= 0).all()
        self.exp, self.log, self.gen = e, lg, p
