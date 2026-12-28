# REPRO — reproduction and independent verification record (PaperBruenDrudge)

Inputs (the zip has 66 entries: 59 regular files and 7 directory entries; sha256):
- `cl-singer-bruen-drudge-paper.pdf` `a20fc1788ad0f37fe7febefbd391b093ed9f5647ab1de1e269521a70c83eff75` (Draft v2, 27 Dec 2026, 11 pp; identical to `paper/singer.pdf` in the zip);
- `cl-singer-bruen-drudge.zip` `877c25d12280c99594912ddf7347948bed94b13b43efd7c5853493e9829375e5` (66 archive entries; 58 lines in `SHA256SUMS`).

Fresh unpack: `supplement_unpack/cl-singer-bruen-drudge/` (the local machine, a separate third machine from A and B) and a fresh unzip on each of two further machines (machine A and machine B; the paper does not name them). The unpack's own `paper/singer.tex` is the author's manuscript
(sha256 `0ad6cc31…`).

## 1. Checksums and the shipped smoke test

`sha256sum -c SHA256SUMS`: **58/58 OK** on the local machine, on machine A and on machine B
(00_sha256 summary `sha 58 ok 0 failed` in each machine's output).

`bash run_check.sh` (local, fresh unpack): seven steps PASS, `QUICK CHECK: PASS`, 14.5 s
wall (`local_run_check.log`). The script builds `gftab.c` with `gcc -O3 -march=native`,
rechecks identities and structure for q=3,5,7; `jlines.py` q=3,5,7; `yspan.py` ten q ≤ 25;
enumeration q=3,5,7 (4(q+1) classes each); relaxed q=3,5; `bd_check.py` q=3,5; and the
superseded spanning condition q ≤ 61 (21 lines equal to `superseded/logs/spanning.log`).
(Note: the script prints `QUICK CHECK: FAIL` but still exits 0 — `SUPPLEMENT_ERRATA.md` §12;
the reproduction checks the printed text.)

## 2. Full reproduction from the fresh unpack, two machines

`records/repro/run_suite.sh <unpack> <outdir> <heavy>` re-runs every computation claimed in
§7 from a fresh unpack: rebuild `gftab` (plain `-O3` fallback for the macOS host), prebuild
the field tables, then the stages (per-machine outputs in `records/repro/machine_a/` and
`records/repro/machine_b/`; per-q files concatenated in the shipped order). The commands and
limits below are those actually run:

| stage | command (from `code/`) | shipped log(s) compared |
|---|---|---|
| identities and structure | `identities.py p k`; `structure_check.py p k` for q=3,5,7,9,11,13 | `identities.log` |
| jlines | `jlines.py p k` for q=3,5,7,9,11,13,17 | `jlines.log` |
| yspan | `yspan.py p k` for the 30 odd prime powers q ≤ 101 | `yspan.log` |
| census, normalised | `census.py p k 2(q+1) 7000 symm`, q=3..31 | `enum_symm_*.log` |
| census, unnormalised | `census.py p k 2(q+1) 2000`, q=3..19 | `enum_all.log`, `enum_all_first_run.log` (q ≤ 19) |
| census, no modular filter | `census.py p k 2(q+1) 600 nomod`, q=3..11 | `enum_nomod.log` |
| parts T | `parts.py p k T 2000`, q=3..29 | `parts_T_*.log` |
| parts Y | `parts.py p k Y 600`, q=3,5 | `parts_Y_small.log` |
| relaxed | `relaxed.py p k`, q=3,5,7,9 | `relaxed.log` |
| bd_check | `bd_check.py p k`, q=3,5,7,9,11 | `bd_check.log` |
| group C | `census.py p k q+1 300`, 18 odd prime powers q ≤ 49 | `full.log` (15 entries) + q=3,7,9 added |
| small proper subgroups | `census.py 7 1 80 300 symm`; `census.py 2 3 45 300 symm` | `small.log` |
| order 17 in PG(3,13) | deposited driver: `census.py 13 1 140 2000 symm xonly=17`; `... xonly=34`; `... xonly=51`; `... xonly=68`. The machine runs used the equivalent loop `census.py 13 1 140 2000 symm`, stopped after x=68 because the shipped log is cut off during x=85; the four lines are identical | `sub17_q13.log` |
| order 5 in PG(3,8) | `census.py 2 3 117 200 symm xonly=10`; `... 450 symm xonly=20`; `... 300 symm xonly=25`; excluded x=5,15,30 (`... 60 symm xonly=5/15/30`) | `sub5_q8.log` |
| superseded spanning | compile `superseded/spanning.c`, 21 q ≤ 61, `diff` against `superseded/logs/spanning.log` head | 21 lines equal (`SPANNING_MATCH=1`) |
| heavy (machine A only) | `census.py 13 1 140 3000 symm xonly=85 rho=0`; `excl.py 13 1 140 85 8 3000 1`; `excl.py 7 1 80 25 5 3000 1`; `census.py 2 3 117 1500 symm xonly=25` | `sub17_q13_x85_rho0.log`, `sub17_q13_x85_rho8_excl.log`, `sub5_q7_x25_rho5_excl.log`, `sub5_q8_x25.log` |

**Limits.** The `census.py`/`solve()` time limit is **per residue** (`SUPPLEMENT_ERRATA.md`
§6). The shipped logs record totals: `sub5_q8_x20.log` 450 s (3 residues × 150 s), `sub5_q8_x25.log`
300 s (2 residues × 150 s), heavy x=25 3000 s (2 residues × 1500 s). The reproduction used the
per-residue limits 200 s, 450 s, 300 s, 60 s (x=10,20,25, excluded) and 1500 s (heavy x=25),
i.e. deliberately longer for x=20, x=25 than the shipped 150 s per residue — outcomes identical
(UNFINISHED at the time-limited x values, excluded at x=5,15,30). The heavy x=25 run is a
`census.py` run (not `excl.py`) compared with the shipped `sub5_q8_x25.log`. For
the normalised enumeration the shipped q=31 run used limit 2400 s (`notes/NOTES.md`); the
reproduction used 7000 s (it finishes far below both). All outcomes are time-normalised in
the comparison.

**Software versions.** Local: Python 3.12.3, numpy 2.4.3, ortools 9.15.6755, scipy 1.17.1, sympy 1.14.0, gcc 13.3.0. Machine A: Python 3.14.4, numpy 2.5.5, ortools 9.15.6755, gcc 15.2.0. Machine B: Python 3.12.15, numpy 2.5.5, ortools 9.15.6755, Apple clang 21.0.0.

**Comparison.** `python3 records/repro/compare_logs.py <shipped logs dir> <machine out dir>`
normalises the timing fields and is strict: every expected reproduced file must exist and be
non-empty; the stage logs are rejected if they contain `Traceback`/`Error`/`UNEXPECTED`/`MODEL_INVALID`
(the per-q files of the concatenated runs, the compiler logs and the local quick-check log are not opened); shipped lines
missing from the reproduction fail unless in the explicit whitelist for that stage (only the
incomplete time-limited q=23 block and the cut-off q=25 header of `enum_all_first_run.log`,
which are not claimed results); extras fail unless whitelisted (the q=3,7,9 group-C entries
absent from `full.log`; the 3 extra lines of `small.log` for x=25; duplicated header lines of
the concatenated per-q logs; the separately run excluded-only lines); the heavy/xonly logs
must exist on machine A and carry an allowed status; `SPANNING_MATCH=1` is required.
Results: **machine A `ALL_STAGES_PASS`** (`machine_a_compare.txt`) and **machine B
`ALL_STAGES_PASS`** (`machine_b_compare.txt`). Every shipped line of every comparable stage
appears in the re-run; no unexpected status.

**Timings (normalised enumeration, seconds).** Shipped: q=29 839, q=31 1062, q=27 385,
q=25 241, q=23 141, q=19 36, q=17 17, q=13 3, q=11 2, q=9 1, q=7 0, q=5 0, q=3 0.
Machine A: 650 (q=29), 737 (q=31), 355 (q=27), 176 (q=25), 108 (q=23), 40 (q=19), 18
(q=17). Machine B: 324, 513, 322, 184, 103, 31, 23, 6 (q=13), 4 (q=11), 2 (q=9), 2 (q=7),
2 (q=5), 1 (q=3). Order-of-magnitude agreement holds; the paper's "14 and 18 minutes" are
the shipped-log figures.

**Heavy runs (machine A, 3000 s limits).**
- `census.py 13 1 140 3000 symm xonly=85 rho=0`: `x=85: UNFINISHED, 0 solutions (3002s)` —
  same as the shipped `sub17_q13_x85_rho0.log`.
- `excl.py 13 1 140 85 8 3000 1`: `UNKNOWN (3000s)` with 28 C0-invariant classes excluded —
  same as shipped.
- `excl.py 7 1 80 25 5 3000 1`: **`INFEASIBLE (2410s)`** with 16 C0-invariant classes
  excluded — an uncertified CP-SAT result where the shipped run of the same command ended
  UNKNOWN (3000 s). With the shipped runs at x=5,10 (INFEASIBLE), the modular exclusions at
  x=15,20 and complementation (rho -> 1 - rho), this reports no further classes beyond the C0-invariant ones (subject to the uncertified solver result)
  for the order-5 subgroup of PG(3,7), consistent with [B25].
- `census.py 2 3 117 1500 symm xonly=25`: UNFINISHED after 3000 s (2 residues × 1500 s) —
  same as shipped `sub5_q8_x25.log` (0 solutions).

**Known gaps (errata, `SUPPLEMENT_ERRATA.md`).** (1) `logs/full.log` has no q=3,7,9 entries
although §7 says odd q ≤ 49; the re-run adds them (all INFEASIBLE). (2) `logs/small.log`
stops after x=20; the re-run reports x=25 UNFINISHED with 2 solutions (the C0-invariant
class and its complement). (3) `enum_all_first_run.log` contains a time-limited incomplete
q=23 block (`FEASIBLE, 96 solutions (900 s)`) — not a result, not re-run. (4) further
code/docstring notes (parts.py, structure_check.py, bd_check.py, run_check.sh exit status,
A′ ↔ q+1−A′) are in `SUPPLEMENT_ERRATA.md` §9–§13.

## 3. Validation and negative controls (`records/repro/negctl.py`, `negctl.log`)

- **Tamper control.** A valid C0-invariant solution is accepted by `check_class` (its
  positive base-line count is 16 at q=3 and 36 at q=5; the class sizes are
  $x(q^2+q+1)=65$ and $403$ lines) and flipping one entry of the vector is rejected by the
  assertion. (`check_class` counts positive base-line tests over a reduced translation
  period; it is not the number of geometric class lines — the record now says so.)
- **Exclusion-encoding control.** Reproducing `excl.py`'s own call gives 16 unnormalised
  rho=5 classes, of which exactly two (indices 6, 8) are normalised (k_0 = max). A normalised
  witness (index 6) satisfies every constraint of the CP-SAT exclusion model with the witness
  removed from the exclusion list: bounds 0 ≤ k_i ≤ kmax, all 570 line rows, the total-weight
  equation, the symmetry k_0 ≥ k_i, and it differs from the other 15 classes (verified
  algebraically); a CP-SAT run of that model returns UNKNOWN in 30 s (search not exhausted).
  The shipped `excl.py ... droplast` removes `known[-1]`, which is NOT normalised (k[0]=3 < 6);
  it cannot free any known normalised class, and the run returns UNKNOWN in 45 s. Infeasibility
  of the full exclusion model rests on the single uncertified 2410 s CP-SAT run on machine A.
  See `SUPPLEMENT_ERRATA.md` §18.
- **Redundant quadratic identity (`quad`).** `census.py … symm quad` returns the same
  solution counts as without (`q=3`: 5; `q=5`: 7; `q=7`: 9).
- **Modular filter.** The `nomod` runs return the same counts as the filtered runs q ≤ 11
  (16, 24, 32, 40, 48).

## 4. Independent re-implementation (`records/repro/independent/indep_bd.py`)

Written from the definitions of the paper, not from `pgm.py` / `census.py`; **valid for
prime q only** (k=1: the subfield is embedded as `0..q−1`; the program raises for k>1):

- own F_{q^4} (the **last** monic irreducible degree-4 polynomial over F_q of a scanned list,
  a primitive element found by an order test; the shipped code uses the first primitive
  polynomial and its table builder);
- own PG(3,q): points F_{q^4}*/F_q* (index modulo M=(q⁴−1)/(q−1)), lines = the q²+q+1 lines
  through ⟨1⟩ translated by the Singer group; all (q²+1)(q²+q+1) lines generated and counted;
- C0 = ⟨g^{2(q+1)}⟩, point orbits = classes mod 2(q+1); line orbits under C0;
- incidence matrix A of point orbits × line orbits; a C0-invariant CL class is a 0/1 vector z
  on the line orbits in the row space of the point–line incidence matrix, i.e. z = Aᵀc, i.e.
  z orthogonal to ker A;
- all 0/1 vectors orthogonal to ker A are enumerated by branching on fractional LP solutions
  (`scipy.optimize.linprog`, HiGHS) — numerical pruning, no exact certificate for pruned
  branches; an LP status 2 (infeasible) prunes, any other failure raises; each accepted
  solution is verified exactly over Q against a basis of ker A.

Results (logs `records/repro/independent/indep_bd_q{3,5,7}.log`):

| q | field poly (lower coeffs) | points M | lines | point orbits | line orbits | distinct patterns (T, Y) | 0/1 solutions | classes x=(q²+1)/2 | n_P distributions |
|---|---|---|---|---|---|---|---|---|---|
| 3 | [2,2,2,1] | 40 | 130 | 8 | 26 | 22 (16 T, 6 Y) | 18 = 1+16+1 | 16 | 8×{2:2,6:3,10:3}, 8×{3:3,7:3,11:2} |
| 5 | [4,4,4,4] | 156 | 806 | 12 | 62 | 50 (36 T, 14 Y) | 26 = 1+24+1 | 24 | 12×{3:2,15:5,21:5}, 12×{10:5,16:5,28:2} |
| 7 | [6,6,6,4] | 400 | 2850 | 16 | 114 | 90 (64 T, 26 Y) | 34 = 1+32+1 | 32 | 16×{4:2,28:7,36:7}, 16×{21:7,29:7,53:2} |

The n_P distributions equal the shipped `enum_all.log` distributions for q=3,5,7 exactly; the
number of distinct patterns equals the shipped `parts_T_small.log` counts (e.g. q=7: 90
patterns, 64 T, 26 Y); the line-orbit count exceeds the pattern count because distinct line
orbits can share a pattern. q=9 was not attempted: the subfield embedding in `indep_bd.py` is
implemented only for prime q (k=1). The re-implementation shares the algebraic model (the
Singer description) with the proofs, which is what it is meant to check; it does not share
the solver or the implementation.

## 5. What was not re-run

The heavy time-limited runs were re-run on machine A to their full limits (and recorded
above); the same on machine B was not done. The incomplete q=23 unnormalised run was not
re-run; the superseded rank computation only on its q ≤ 61 slice (its q < 2000 logs were
read, not re-run). The proper-subgroup searches that end UNFINISHED/UNKNOWN are not
settled (except q=7, x=25, rho=5, now INFEASIBLE). Every finite result claimed in §7 is
reproduced (`ALL_STAGES_PASS` on both machines), except the four 50-minute time-limited runs and
five heavy runs, which were re-run on machine A only (the q=7, x=25, rho=5 exclusion outcome is a
single uncertified INFEASIBLE run on machine A; the shipped run ended UNKNOWN).
