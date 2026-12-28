#!/usr/bin/env python3
"""compare_logs.py <shipped_logs_dir> <out_dir> [A|B]

Compares every reproduced stage with the shipped logs of the author's supplement after
normalising timing fields.  Records are keyed by q: each shipped stage is compared, block
by block (q key), with the reproduced output; missing or extra lines are FAIL unless in the
explicit whitelist of that stage.  It also requires the reproduced files to exist, a clean
status (no Traceback/Error/UNEXPECTED), the checksum summary "sha 58 ok 0 failed", the
SPANNING_MATCH=1 line, and the heavy logs on machine A.  Exit 0 iff every stage passes."""
import re, sys, os
from collections import Counter

def norm(s):
    s = re.sub(r'\(setup \d+s\)', '', s)
    s = re.sub(r'\((\d+)s\)', '(Xs)', s)
    s = re.sub(r'\((\d+)s, (\d+) worker\(s\)\)', '(time, workers)', s)
    s = re.sub(r' \d+s, (\d+) worker', ' time, \\1 worker', s)
    s = s.replace('LIST DONE', '').strip()
    s = re.sub(r'\s+', ' ', s)
    return s

def blocks(path):
    """dict q -> Counter of normalised lines (a line starting with 'q=N' opens block N)."""
    out = {}; cur = None
    for l in open(path, encoding='utf-8', errors='replace'):
        n = norm(l)
        if not n: continue
        m = re.match(r'^q=(\d+)\b', n)
        if m:
            cur = m.group(1); out.setdefault(cur, Counter())[n] += 1
        elif cur is not None:
            out[cur][n] += 1
        else:
            out.setdefault(None, Counter())[n] += 1
    return out

# stage: shipped -> reproduced files; allowed_missing_q : set of q keys whose shipped lines may be
# absent; allowed_extra : predicate(q, line) for extra lines in kept q blocks
STAGES = [
    ('identities.log', ['01_identities.log'], set(), None, False),
    ('jlines.log', ['02_jlines.log'], set(), None, False),
    ('yspan.log', ['03_yspan.log'], set(), None, False),
    ('enum_symm_small.log', ['04_census_symm.log'], set(), None, True),
    ('enum_symm_19_23.log', ['04_census_symm.log'], set(), None, True),
    ('enum_symm_25_27.log', ['04_census_symm.log'], set(), lambda q, m: q == '29', True),
    ('enum_symm_29.log', ['04_census_symm.log'], set(), None, True),
    ('enum_symm_31.log', ['04_census_symm.log'], set(), None, True),
    ('enum_all.log', ['05_census_full.log'], set(), None, True),
    ('enum_all_first_run.log', ['05_census_full.log'], {'23', '25'}, None, True),
    ('enum_nomod.log', ['06_census_nomod.log'], set(), None, True),
    ('parts_T_small.log', ['07_partsT.log'], set(), None, True),
    ('parts_T_11_27.log', ['07_partsT.log'], set(), None, True),
    ('parts_T_29.log', ['07_partsT.log'], set(), None, True),
    ('parts_Y_small.log', ['07_partsY.log'], set(), None, True),
    ('relaxed.log', ['08_relaxed.log'], set(), None, False),
    ('bd_check.log', ['09_bd_check.log'], set(), None, False),
    ('small.log', ['11_small.log'], set(),
     lambda q, m: q == '7' and (m.startswith('x=25: UNFINISHED, 2 solutions') or
                                m.startswith('1 with (n: number of orbits) = {4: 10, 28: 35, 36: 35}') or
                                m.startswith('1 with (n: number of orbits) = {21: 35, 29: 35, 53: 10}')), False),
    ('sub17_q13.log', ['11_sub17_q13.log'], set(),
     lambda q, m: q == '13' and m.startswith('q=13 |H|=17 N=140: 1830 line patterns'), False),
    ('sub5_q8.log', ['11_sub5_q8.log', '11_sub5_q8_excl.log'], set(),
     lambda q, m: q == '8' and m.startswith('q=8 |H|=5 N=117: 949 line patterns'), False),
]

def compare_stage(ship, out, shipname, repnames, allow_missing_q, allow_extra, allow_other_q):
    sp = os.path.join(ship, shipname)
    if not os.path.exists(sp):
        print(f'{shipname}: FAIL — shipped file missing'); return False
    rl = Counter(); ok = True
    for r in repnames:
        rp = os.path.join(out, r)
        if not os.path.exists(rp):
            print(f'{shipname}: FAIL — reproduced file {r} missing'); ok = False; continue
        txt = open(rp, encoding='utf-8', errors='replace').read()
        if not txt.strip():
            print(f'{shipname}: FAIL — reproduced file {r} empty'); ok = False
        for bad in ('Traceback', 'Error', 'UNEXPECTED', 'MODEL_INVALID'):
            if bad in txt:
                print(f'{shipname}: FAIL — {r} contains {bad!r}'); ok = False
        for q, c in blocks(rp).items():
            for m, n in c.items(): rl[(q, m)] += n
    sb = blocks(sp)
    missing = Counter(); extra = Counter()
    for q, c in sb.items():
        if q in allow_missing_q:
            continue
        rc = Counter({m: n for (qq, m), n in rl.items() if qq == q})
        for m, n in (c - rc).items(): missing[(q, m)] += n
        for m, n in (rc - c).items():
            if allow_extra and allow_extra(q, m): continue
            extra[(q, m)] += n
    shipped_qs = set(sb)
    for (q, m), n in rl.items():
        if q in shipped_qs: continue
        if allow_other_q: continue
        if allow_extra and allow_extra(q, m): continue
        extra[(q, m)] += n
    if shipname == 'small.log':
        # the q=7 x=25 lines of the re-run must be present in the reproduced small log
        need = [m for (q, m) in rl if q == '7' and m.startswith('x=25: UNFINISHED, 2 solutions')]
        if not need:
            print(f'{shipname}: FAIL — the reproduced small.log lacks the x=25 line'); ok = False
    st = 'PASS' if (not missing and not extra and ok) else 'FAIL'
    print(f'{shipname}: {st} (q blocks {len(shipped_qs)}, shipped lines {sum(sum(c.values()) for c in sb.values())}, '
          f'missing {sum(missing.values())}, extra {sum(extra.values())})')
    for (q, m) in list(missing)[:5]: print('   MISSING q=' + str(q) + ':', m[:150])
    for (q, m) in list(extra)[:5]: print('   EXTRA q=' + str(q) + ':', m[:150])
    return st == 'PASS'

def main(ship, out, machine='A'):
    ok_all = True
    # checksum summary
    p = os.path.join(out, '00_sha256_summary.txt')
    s = open(p).read().strip() if os.path.exists(p) else ''
    ok = (s == 'sha 58 ok 0 failed')
    print(f'checksum summary: {"PASS" if ok else "FAIL"} ({s!r})'); ok_all &= ok
    pp = os.path.join(out, '00_tab_prebuild.log')
    ptxt = open(pp).read().strip() if os.path.exists(pp) else ''
    if ptxt not in ('tables 56', 'tables 58'):
        print('field tables: FAIL — 00_tab_prebuild.log missing or incomplete'); ok_all = False
    else:
        print('field tables:', ptxt)
    for shipname, repnames, amq, aex, aoq in STAGES:
        ok_all &= compare_stage(ship, out, shipname, repnames, amq, aex, aoq)
    # group C: shipped 15 q blocks; reproduced adds q=3,7,9 (headers + INFEASIBLE x lines)
    sp = os.path.join(ship, 'full.log'); rp = os.path.join(out, '10_fullC.log')
    sb = blocks(sp); rb = blocks(rp)
    missing = Counter(); extra_ok = True; xq = []
    extra0 = Counter()
    for q, c in sb.items():
        rc = rb.get(q, Counter()); missing += (c - rc)
        for m, n in (rc - c).items(): extra0[(q, m)] += n
    for q in rb:
        if q not in sb:
            xq.append(q)
            has_x = False
            for m in rb[q]:
                if 'x=' in m:
                    has_x = True
                    if 'INFEASIBLE' not in m: extra_ok = False
                elif not m.startswith('q=' + str(q) + ' '):
                    extra_ok = False
            if not has_x: extra_ok = False
    ok = (not missing) and not extra0 and sorted(xq) == ['3', '7', '9'] and extra_ok
    print(f'full.log: {"PASS" if ok else "FAIL"} (missing {sum(missing.values())}, extra q blocks {sorted(xq)}, added x lines INFEASIBLE {extra_ok})')
    ok_all &= ok
    # heavy / xonly logs
    print('\nxonly / heavy logs:')
    required_A = {
        '13_sub17_q13_x85_rho0.log': ('UNFINISHED',),
        '13_sub17_q13_x85_rho8_excl.log': ('UNKNOWN',),
        '13_sub5_q7_x25_rho5_excl.log': ('INFEASIBLE',),
        '13_sub5_q8_x25_3000.log': ('UNFINISHED',),
    }
    plain = {
        '11_sub5_q8_x10.log': ('INFEASIBLE',),
        '11_sub5_q8_x20.log': ('UNFINISHED',),
        '11_sub5_q8_x25.log': ('UNFINISHED',),
        '11_sub5_q8_excl.log': ('excluded by the modular equality',),
    }
    for fn, allowed in plain.items():
        p = os.path.join(out, fn)
        if not os.path.exists(p):
            print(f'  {fn}: FAIL missing'); ok_all = False; continue
        raw = open(p, errors='replace').read()
        bad = any(t in raw for t in ('Traceback', 'Error', 'UNEXPECTED', 'MODEL_INVALID'))
        txt = ' | '.join(norm(l) for l in raw.splitlines())
        good = any(a in txt for a in allowed) and not bad
        print(f'  {fn}: {"ok" if good else "FAIL"} -> {txt[:170]}'); ok_all &= good
    for fn, allowed in required_A.items():
        p = os.path.join(out, fn)
        if not os.path.exists(p):
            if machine == 'A':
                print(f'  {fn}: FAIL missing on machine A'); ok_all = False
            else:
                print(f'  {fn}: not run on machine B (heavy, machine A only)')
            continue
        raw = open(p, errors='replace').read()
        bad = any(t in raw for t in ('Traceback', 'Error', 'UNEXPECTED', 'MODEL_INVALID'))
        txt = ' | '.join(norm(l) for l in raw.splitlines())
        good = any(a in txt for a in allowed) and not bad
        print(f'  {fn}: {"ok" if good else "FAIL"} -> {txt[:170]}'); ok_all &= good
    p = os.path.join(out, '12_spanning.log')
    if not os.path.exists(p):
        print('spanning: FAIL missing'); ok_all = False
    else:
        txt = open(p).read().strip(); print('spanning:', txt); ok_all &= ('SPANNING_MATCH=1' in txt)
    print('\nALL_STAGES_PASS' if ok_all else '\nSOME_STAGE_DIFFERS')
    return 0 if ok_all else 1

if __name__ == '__main__':
    m = sys.argv[3] if len(sys.argv) > 3 else ('A' if 'machine_a' in sys.argv[2] else 'B')
    sys.exit(main(sys.argv[1], sys.argv[2], m))
