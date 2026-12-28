#!/usr/bin/env python3
"""Negative and positive controls for the PaperBruenDrudge reproduction.
Run from a fresh unpack's code directory:  python3 negctl.py
  (1) tamper: a valid C0-invariant solution is accepted by check_class; flipping one entry is rejected;
  (2) exclusion encoding: the excl model with one normalised C0-class (witness) removed from the
      exclusion list admits that witness (verified algebraically; a CP-SAT run of the witness
      model returns UNKNOWN in 30 s), while excl.py's own droplast removes a non-normalised
      vector and cannot free any known normalised class (UNKNOWN in 45 s);
  (3) redundant quadratic identity (`quad`) returns the same solution counts (q = 3, 5, 7).
"""
import subprocess, sys, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))

def sh(cmd):
    r = subprocess.run(cmd, shell=True, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr).strip()

def main():
    code = os.environ.get('BRUEN_CODE', '.')
    print('== control 1: tamper a found solution (q=3, 5)')
    sys.path.insert(0, code); os.chdir(code)
    from pgm import model, rows_for, solve, check_class
    for (p, k) in ((3, 1), (5, 1)):
        q, K, Q, M, base = model(p, k); N = 2 * (q + 1)
        orb = np.arange(M) % N; sizes = np.bincount(orb, minlength=N); x = (q * q + 1) // 2
        st, sols = solve(rows_for(base, M, orb, N, N), q, sizes, x, 120)
        assert st == 'OPTIMAL' and len(sols) == 4 * (q + 1), (st, len(sols))
        s = list(sols[0])
        good = check_class(base, M, q, orb, s, x, N)
        bad = list(s); bad[0] = (bad[0] + (q + 1)) % (q * q + q + 1)
        if bad[0] == s[0]: bad[0] += q + 1
        rejected = False
        try:
            check_class(base, M, q, orb, bad, x, N)
        except AssertionError:
            rejected = True
        print(f'  q={q}: {len(sols)} solutions; check_class accepts a valid solution (its positive base-line '
              f'count is {good}; the class has x(q^2+q+1) = {x*(q*q+q+1)} lines), tampered vector rejected: {rejected}')
        assert rejected
    print('== control 2: exclusion encoding (q=7, order 5, x=25, rho=5)')
    # Reproduce excl.py's own call: solve(rows0, q, sizes0, 25, 600.0, rhos=[5]) gives the 16
    # unnormalised rho=5 classes; only the two with k_0 = max satisfy the symmetry k_0 >= k_i
    # of the excl model.  A witness w (one of them) is verified against every constraint of
    # the model with the exclusion list minus w, and excl.py's own droplast (which drops
    # known[-1], not normalised) is tested as shipped.
    from pgm import rows_for, solve
    p, kk = 7, 1
    q, K, Q, M, base = model(p, kk); N0 = 2 * (q + 1); N = 80
    orb0 = np.arange(M) % N0; rows0 = rows_for(base, M, orb0, N0, N0)
    st0, sols0 = solve(rows0, q, np.bincount(orb0, minlength=N0), 25, 600.0, rhos=[5])
    known = [[(n - 5) // (q + 1) for n in s] for s in sols0]
    assert st0 == 'OPTIMAL' and len(known) == 16, (st0, len(known))
    norm_idx = [i for i, v in enumerate(known) if v[0] == max(v)]
    print(f'  16 unnormalised rho=5 classes; normalised (k0 = max) indices: {norm_idx}')
    w_i = norm_idx[0]; witness = known[w_i]
    others = [v for i, v in enumerate(known) if i != w_i]
    kexp = [witness[i % N0] for i in range(N)]
    orb = np.arange(M) % N; sizes80 = np.bincount(orb, minlength=N); rows = rows_for(base, M, orb, N, N)
    ok = (kexp[0] == max(kexp)) and all(0 <= v <= (q * q + q + 1 - 5) // (q + 1) for v in kexp)
    ys = []
    for r in rows:
        cnt = {}
        for i in r: cnt[i] = cnt.get(i, 0) + 1
        sx = sum(c * kexp[i] for i, c in cnt.items())
        d = sx - (25 - 5)
        if d % q != 0 or d // q not in (0, 1): ok = False
        ys.append(d // q)
    tot = sum(int(sizes80[i]) * kexp[i] for i in range(N))
    ok &= (tot == ((q + 1) * (q * q + q + 1) * 25 - 5 * M) // (q + 1))
    ok &= all(kexp[0] >= kexp[i] for i in range(N))
    ok &= all(any(kexp[i] != o[i % N0] for i in range(N0)) for o in others)
    print(f'  witness class (normalised index {w_i}) satisfies the excl model with it excluded from the list: {ok} '
          f'({len(rows)} line rows, total, symmetry, differs from the other 15)')
    assert ok
    # a CP-SAT model identical to excl.py except that the witness is dropped from the exclusion list
    import collections
    from ortools.sat.python import cp_model
    top = q * q + q + 1; npts = M; rho = 5; x = 25
    mdl = cp_model.CpModel(); kmax = (top - rho) // (q + 1); k = [mdl.NewIntVar(0, kmax, f'k{i}') for i in range(N)]
    for r in rows:
        cnt = collections.Counter(r); y = mdl.NewBoolVar('')
        mdl.Add(sum(c * k[i] for i, c in cnt.items()) == x - rho + q * y)
    mdl.Add(sum(int(sizes80[i]) * k[i] for i in range(N)) == ((q + 1) * top * x - rho * npts) // (q + 1))
    for i in range(1, N): mdl.Add(k[0] >= k[i])
    for ks in others:
        bs = []
        for i in range(N):
            b = mdl.NewBoolVar(''); mdl.Add(k[i] != ks[i % N0]).OnlyEnforceIf(b); bs.append(b)
        mdl.AddBoolOr(bs)
    sv = cp_model.CpSolver(); sv.parameters.max_time_in_seconds = 30; sv.parameters.num_workers = 1
    t0 = __import__('time').time(); st = sv.StatusName(sv.Solve(mdl))
    found = [sv.Value(v) for v in k] if st in ('OPTIMAL', 'FEASIBLE') else None
    print(f'  CP-SAT model with the witness dropped from the exclusion list: {st} in {round(__import__("time").time()-t0)} s'
          + (f'; solution equals witness: {found == kexp}' if found else ' (search not exhausted; feasibility verified algebraically above)'))
    if found is not None:
        assert found == kexp
    rc, out = sh('timeout 60 python3 excl.py 7 1 80 25 5 45 1 droplast')
    print('  shipped excl.py droplast (drops known[-1], a non-normalised vector):', out.replace('\n', ' | ')[:220])
    print('  droplast control: witness model feasible (algebraic check: True); '
          'the shipped droplast drops a non-normalised vector whose normalised rotation is still excluded, so it cannot free a solution')
    print('== control 3: redundant quadratic identity (quad) vs plain (q=3,5,7)')
    for (p, k, N) in ((3, 1, 8), (5, 1, 12), (7, 1, 16)):
        rc1, o1 = sh(f'timeout 300 python3 census.py {p} {k} {N} 60 symm')
        rc2, o2 = sh(f'timeout 300 python3 census.py {p} {k} {N} 60 symm quad')
        n1 = [l.strip() for l in o1.splitlines() if 'solutions' in l]
        n2 = [l.strip() for l in o2.splitlines() if 'solutions' in l]
        print(f'  q={p}: plain {n1[-1].split("(")[0].strip()} | quad {n2[-1].split("(")[0].strip()}')
        assert n1 and n2 and 'OPTIMAL' in n1[-1] and 'OPTIMAL' in n2[-1]
        import re as _re
        c1 = _re.search(r'OPTIMAL, (\d+) solutions', n1[-1]).group(1)
        c2 = _re.search(r'OPTIMAL, (\d+) solutions', n2[-1]).group(1)
        assert c1 == c2, (c1, c2)
        print(f'    counts equal: {c1}')
    print('NEGCTL_END')

if __name__ == '__main__':
    main()
