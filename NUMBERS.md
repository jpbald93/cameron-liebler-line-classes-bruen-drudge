# NUMBERS — numbers in the paper and where they come from

All computations are in `supplement/cl-singer-bruen-drudge/` (the fresh unpack of the author's
zip) and `records/repro/`. Commands are run from the unpack's `code/` directory.

## Inputs

- `cl-singer-bruen-drudge.zip` sha256 `877c25d12280c99594912ddf7347948bed94b13b43efd7c5853493e9829375e5`,
  691,406 bytes, 66 archive entries = 59 regular files + 7 directory entries; 58 lines in
  `SHA256SUMS` (the 59th file is `SHA256SUMS` itself); `sha256sum -c SHA256SUMS`: 58/58 OK on
  three machines (`REPRO.md` §1).
- `cl-singer-bruen-drudge-paper.pdf` sha256 `a20fc1788ad0f37fe7febefbd391b093ed9f5647ab1de1e269521a70c83eff75`
  = `paper/singer.pdf` in the zip (identical); author manuscript `paper/singer.tex` sha256
  `0ad6cc3104fa430ee20edef16de243bc7bf0005c94bc1dfa305b0c2538cc035f`.

## §1–§3 numbers (statements)

- `2(q+1)` rays / `C_0`-orbits of points, each `(q²+1)/2` points; `q+1` directions; `4(q+1)`
  Bruen–Drudge classes and complements; the diagonal and opposite pairs $2(q+1)$ of Lemma 6.2; `(q-1)/2`, `(q+1)/2` points
  of a secant/external line: definitions and statement counts of the paper (hand arithmetic).
- `q=2,4,16,256` (the known even $q$ with $q²+1$ prime); `q=3,5,9,11,19,25,29,…` odd prime
  powers with `(q²+1)/2` prime (re-derived by hand, `LAYER14.md` row 8).
- Remark 6.4: exact recomputation in Z[ζ_{q+1}] (`records/repro/yspan_exact_small.log`):
  q=3 min 32, bound 16; q=5 min 48, bound 36; `yspan.log` (FFT) agrees (32.0, 48.0).

## §7 — computations (shipped logs; all reproduced byte-semantically, `compare_logs.py`)

**Exhaustive enumeration, normalised (`census.py p k 2(q+1) 7000 symm`; `[k_0=max]`; the q=31 shipped run used limit 2400 s, the reproduction 7000 s):**
`solutions = q+2` for q = 3,5,7,9,11,13,17,19,23,25,27,29,31:

| q | line patterns | solutions | shipped s | machine B s |
|---|---|---|---|---|
| 3 | 22 | 5 | 0 | 1 |
| 5 | 50 | 7 | 0 | 2 |
| 7 | 90 | 9 | 0 | 2 |
| 9 | 142 | 11 | 1 | 2 |
| 11 | 206 | 13 | 2 | 4 |
| 13 | 282 | 15 | 3 | 6 |
| 17 | 470 | 19 | 17 | 23 |
| 19 | 582 | 21 | 36 | 31 |
| 23 | 842 | 25 | 141 | 103 |
| 25 | 990 | 27 | 241 | 184 |
| 27 | 1150 | 29 | 385 | 322 |
| 29 | 1322 | 31 | 839 | 324 |
| 31 | 1506 | 33 | 1062 | 513 |

The two value distributions per q (e.g. q=29: 29 with {15:2, 435:29, 465:29} and 2 with
{406:29, 436:29, 856:2}; q=31: 31 with {16:2, 496:31, 528:31} and 2 with {465:31, 497:31,
977:2}) are in the logs.

**Unnormalised (`census.py p k 2(q+1) 2000`):** `4(q+1)` solutions: q=3:16, 5:24, 7:32, 9:40,
11:48, 13:56, 17:72, 19:80 (`enum_all.log` q ≤ 13, `enum_all_first_run.log` q=11–19; the
q=23 block there is `FEASIBLE, 96 solutions (900 s)`, time-limited and not a result).

**No modular filter (`... nomod`):** q=3:16, 5:24, 7:32, 9:40, 11:48 — same counts.

**Parts T (`parts.py p k T 2000`):** q+2 solutions for q=3..29 (5,7,9,11,13,15,19,21,25,27,29,
31); patterns (T,Y) per q: (16,6), (36,14), (64,26), (100,42), (144,62), (196,86), (324,146),
(400,182), (576,266), (676,314), (784,366), (900,422).

**Relaxed (`relaxed.py p k`):** q=3:5, 5:7, 7:9, 9:11 solutions with k_0 = max.

**Parts Y (`parts.py p k Y 600`):** q=3: 20 solutions; q=5: **12579** solutions (54 value
distributions).

**bd_check (`bd_check.py p k`):** q=3:16, 5:24, 7:32, 9:40, 11:48 classes, PASS; the two cases
in the ratio 2(q+1) : 2(q+1) (8:8, 12:12, 16:16, 20:20, 24:24).

**yspan (`yspan.py p k`):** 30 odd prime powers q ≤ 101 (3,5,7,9,11,13,17,19,23,25,27,29,31,
37,41,43,47,49,53,59,61,67,71,73,79,81,83,89,97,101) PASS; rank q+1 (numerically) for the 13
q ≤ 31 with a (d) row: 3,5,7,9,11,13,17,19,23,25,27,29,31; the other 17 have only (a)–(c).
The identity (b) excludes the trivial character (m=0); the bound (c) is tested only for
2m ≢ 0 (mod q+1), i.e. other than the trivial character and η_L.

**Identity and structure checks:** `identities.py` and `structure_check.py` q=3..13; PASS (`identities.py` 60/60 in each row except (T4) 120/120; `structure_check.py` q(q²+q) iterations: 36, 150, 392, 810, 1452, 2366 — each of the q²+q non-spread lines through the fixed point met q times, e.g. 12 distinct lines at q=3);
`jlines.py` q=3..17, q=11 (4): 48/48 classes, 62 direction sets (q=3: 16/16, 6 sets; q=5:
24/24, 14; q=7: 32/32, 26; q=9: 40/40, 42; q=11: 48/48, 62).

**Group C (`census.py p k q+1 300`):** no solution for the 18 odd prime powers q ≤ 49
(shipped `full.log`: 15 entries q=5–49; re-run: 18 entries including q=3,7,9, all INFEASIBLE —
`SUPPLEMENT_ERRATA.md` §1).

**Proper subgroups:** order 17 in PG(3,13): x=17 INFEASIBLE (74 s shipped; 58 s machine B),
x=34 INFEASIBLE (367 s; 190 s machine B), x=51,68 excluded; order 5 in PG(3,7): x=5
INFEASIBLE (0 s), x=10 INFEASIBLE (10 s), x=15,20 excluded, x=25 (not in the shipped log;
re-run: UNFINISHED, 2 solutions whose distributions are those of the Bruen–Drudge class and
its complement); order 13 in PG(3,8): x=13 INFEASIBLE, x=26 excluded; order 5 in PG(3,8):
x=10 INFEASIBLE (62 s), x=5,15,30 excluded, x=20 UNFINISHED (450 s), x=25 UNFINISHED
(300 s); exclusions with the C0-invariant classes removed (`excl.py`): q=13, x=85, rho=0:
UNFINISHED 3000 s (a census.py run); q=13, x=85, rho=8: UNKNOWN 3000 s (28 classes
excluded); q=7, x=25, rho=5: shipped UNKNOWN 3000 s (16 classes excluded; machine A re-run:
INFEASIBLE 2410 s); q=8, x=25 (census.py, no exclusion): UNFINISHED 3000 s.

**Superseded rank condition:** `superseded/logs/spanning_first_pair.log` (184 q entries,
3..999, + DONE), `…_2000.log` (139 entries, 1001–1999; 323 odd prime powers in all),
`spanning.log` (80 q entries, all pairs q ≤ 349; 174 pairs at q=349), `spanning_details.log`
(q=169: A′=30,50,120,140; q=289: A′=30,70,220,260; paired A′ ↔ q+1−A′).

## §9 verification numbers

- 58 SHA256SUMS lines, 58/58 OK (local, machine A, machine B).
- `run_check.sh`: 7 steps, `QUICK CHECK: PASS`, 14.5 s locally.
- 66 archive entries = 59 files + 7 dirs.
- Machine B full suite: ALL_STAGES_PASS (`records/repro/compare_logs.py`), timings in
  `REPRO.md` §2; machine A: see `REPRO.md` §2.
- independent re-implementation (`indep_bd.py`, prime q only): q=3: 18 solutions (1 empty, 16 classes x=5,
  1 full), 26 line orbits; q=5: 26 solutions (1+24+1), 62 line orbits; q=7: 34 solutions
  (1+32+1), 114 line orbits, 90 distinct patterns (64 T, 26 Y); n_P distributions match the
  shipped enumeration exactly (`records/repro/independent/indep_bd_q3.log`, `_q5.log`,
  `_q7.log`).
- controls: `records/repro/negctl.log` (tamper: valid solution accepted — positive base-line count 16 and 36, class sizes 65 and 403 — tampered vector rejected; normalised witness (index 6) satisfies the exclusion model with the witness removed algebraically, CP-SAT UNKNOWN in 30 s; shipped `droplast` removes a non-normalised vector (cannot free a known normalised class), UNKNOWN 45 s; quad identity same counts at q=3,5,7).
- machine A: `machine_a_compare.txt` ALL_STAGES_PASS; heavy logs: q=13 x=85 rho=0 UNFINISHED 3002 s; q=13 x=85 rho=8 excl UNKNOWN 3000 s; q=7 x=25 rho=5 excl INFEASIBLE 2410 s; q=8 x=25 UNFINISHED 3000 s.
