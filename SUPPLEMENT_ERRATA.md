# SUPPLEMENT_ERRATA — notes on the author's verbatim supplement

The author's archive `cl-singer-bruen-drudge.zip` is kept verbatim (pinned by SHA256SUMS and
its own sha256). The records below are differences between what the shipped `README.md` and
`notes/NOTES.md` say, or what the shipped logs contain, and what the fresh reproduction shows.
None affects a theorem; each is recorded so that a reader of the deposit is not misled by the
shipped files.

1. **`logs/full.log` lacks q = 3, 7, 9.** The paper §7 says "The group C gives no solution for
   odd q ≤ 49", but `logs/full.log` (15 entries: q = 5, 11, 13, 17, 19, 23, 25, 27, 29, 31, 37,
   41, 43, 47, 49) has no entries for q = 7 and q = 9 (and none for q = 3, the first odd prime
   power). The objects were re-run from the fresh unpack (`census.py p k q+1 300` with
   N = q+1: q = 3 → N = 4; q = 7 → N = 8; q = 9 → N = 10): all three INFEASIBLE (0 s; pattern
   counts 14, 58, 92). With them the log covers all 18 odd prime powers q ≤ 49. No change to
   the paper sentence.
2. **Mathlib commit given twice in `notes/NOTES.md`.** Line 38 says `d7415179` (26 Dec 2026)
   and line 78 says `4d615969` (26 Dec 2026); the paper's §9 used `4d615969`. The prior-art
   re-run of 28 December 2026 was made on Mathlib master `b7808c32` (file-tree check, 9,598
   files, no Liebler/Bruen/Drudge/Singer file).
3. **`logs/small.log` stops after x = 20** (the order-5 subgroup of PG(3,7)): the x = 25 line
   is absent (the run was cut off; `notes/NOTES.md` says so). The re-run with the 300 s-per-
   residue limit names the x = 25 status: `UNFINISHED, 2 solutions` — two solutions whose
   distributions are those of the Bruen–Drudge class and its complement ({4: 10, 28: 35,
   36: 35} and {21: 35, 29: 35, 53: 10} on the 80 orbits). The exclusion run for x = 25
   (`excl.py 7 1 80 25 5`, rho=5; `logs/sub5_q7_x25_rho5_excl.log`) ended UNKNOWN after
   3000 s as shipped; the machine-A re-run returned INFEASIBLE after 2410 s (uncertified
   CP-SAT), which reports no further classes beyond the C0-invariant ones (subject to the uncertified solver result)
   (§9.2, §11 of the paper).

4. **"patterns" in `parts.py` logs are distinct point-orbit patterns, not line orbits.**
   For q = 3 the count "patterns {'T': 16, 'Y': 6}" (22) is the number of distinct sorted
   tuples of orbit ids among the lines; the lines fall into 26 C0-orbits (16 T + 10 Y
   line orbits; `records/repro/independent/indep_bd_q3.log` reproduces 22 distinct patterns
   and 26 line orbits). The solver rows depend only on the pattern, so nothing changes; the
   word "patterns" is the programme's own.
5. **`run_check.sh` uses `gcc -O3 -march=native`; on the macOS host the build needed a plain
   `gcc -O3`** in the reproduction script; the author's `run_check.sh` itself was run on the
   local (Linux) machine only (`QUICK CHECK: PASS`, 14.5 s). In the `run_suite.sh` of this
   deposit every gcc line has a plain `-O3` fallback.
6. **The time limits in `census.py` are per residue** (`solve()` loops over the allowed
   residues, each with its own `max_time_in_seconds = limit`). The shipped logs record the
   totals over residues (`sub5_q8_x20.log`: 450 s = 3 residues × 150 s; `sub5_q8_x25.log`:
   300 s = 2 residues × 150 s; `sub5_q7_x25_rho5_excl.log`: 3000 s for rho=5 alone). The
   reproduction used different per-residue limits for the order-5 searches of PG(3,8)
   (450 s and 300 s per residue for x=20 and x=25; 200 s for x=10) and 1500 s per residue for
   the heavy x=25 census run — see `REPRO.md` §2; outcomes are identical because the
   comparison normalises the times. The heavy x=25 run is a `census.py` run compared with
   `sub5_q8_x25.log` (not an `excl.py` run; an earlier version of this item wrongly named a
   `sub5_q8_x25_rho5_excl.log`). This is a clarification, not a discrepancy.

7. **`notes/NOTES.md` "Spanning condition" statements.** NOTES says the strong form fails
   modulo three primes for q = 169 (A′ = ±30, ±50) and q = 289 (A′ = ±30, ±70) and that the
   pair (0,2) has full rank for all q < 2000; the shipped `superseded/logs/spanning_details.log`
   lists q = 169: A′ = 30, 50, 120, 140 and q = 289: A′ = 30, 70, 220, 260 (four A′ each, the
   sign pairs up to A′ ↔ q+1−A′); paper Remark 8.1 says four directions B have rank
   q−1 modulo the primes tried — matches the details log.
8. **`enum_all_first_run.log`**: contains the complete q = 11, 13, 17, 19 blocks, then the
   q = 23 block `FEASIBLE, 96 solutions (900s)` (a time-limited, incomplete run) and a q = 25
   header cut off. The paper's sentence "Without the normalisation the full lists of 4(q+1)
   solutions were obtained for q ≤ 19" is right; the q = 23 block is not a result and was not
   re-run.

9. **`parts.py` docstring versus its `kind()`.** The docstring says `which = T : lines tangent to two
   quadrics (transversals of an axis pair) and spread lines`; `kind()` assigns `S` only when every
   direction occurs once, and the spread lines of this model have two points on each of (q+1)/2
   directions (nt = 0), so they are classified `Y` and no `S` pattern ever occurs (the logs show
   `{'T': ..., 'Y': ...}` only). The T runs therefore use the two-tangent patterns alone (with the
   total-weight equation), a weaker linear system than "T plus spread lines" whose
   computational conclusion is the stronger one (the known solutions satisfy the spread-line
   equations too). The paper §7 was reworded accordingly; the shipped code is kept verbatim.
10. **`structure_check.py` docstring item (3).** The docstring lists "(3) all point counts n_P of the
    Bruen–Drudge class are congruent modulo q+1", but the code implements only its items (1) and
    (2). The reproduction and `STATEMENT_SHEET.md` were corrected; item (3) is not claimed as
    checked by that program.
11. **`bd_check.py` docstring stale labels.** The docstring cites "Theorem 1.2(a), eq. (5)" for
    u^-(z) = eps eta(a_o(z)) — the statement is Theorem 1.4(a) — and "(c) ... [proof of Theorem
    1.4]" for w = w_* — the two forms of w are used in the proof of Theorem 1.1. Code unchanged;
    the paper's labels are correct.
12. **`run_check.sh` exit status.** The script prints `QUICK CHECK: FAIL` but its last command
    is an `echo`, so it still exits 0; a caller must read the printed line (the reproduction
    checks the text `QUICK CHECK: PASS`). Not a mathematical issue.
13. **`A′ ↔ q + 1 − A′`.** The exceptional pairs in `superseded/logs/spanning_details.log` are
    q=169: A′ = 30, 50, 120, 140 (30 ↔ 170−30=140; 50 ↔ 120) and q=289: 30, 70, 220, 260
    (30 ↔ 290−30=260; 70 ↔ 220): the pairing is A′ ↔ q+1−A′, not q−A′ (an earlier version of
    this file said q−A′; corrected).

14. **`pgm.solve` solver statuses.** The shipped `solve()` maps only `UNKNOWN`, `FEASIBLE` and
    `OPTIMAL` explicitly; any other status (e.g. `MODEL_INVALID`) leaves the initial string
    `INFEASIBLE`. The printed aggregate statuses are `OPTIMAL`, `INFEASIBLE`, `UNFINISHED` or
    `UNKNOWN` only, but they cannot exclude a hidden non-standard status inside the wrapper;
    this limitation is stated in the paper's §9.5. The comparator rejects the token
    `MODEL_INVALID` in the compared logs. Recorded; the shipped code is unchanged.
15. **`pgm.check_class` docstring.** It says it "returns the number of class lines"; it returns
    the count of positive base-line tests over one translation period (each base line once),
    not the number of geometric class lines ($x(q^2+q+1)$). The paper's §9.4 and `REPRO.md`
    §3 use the correct description.
16. **Author README "not checked by an expert" / "read only by their (AI) author".** This is
    the state of the author's own archive (Draft v2, 27 December 2026) and predates the
    reading recorded in the deposit: the four automated model reviews of layer 12, the
    layer-13 blind restatement, and the statement-by-statement audits of layers 14–15; the
    author's own hand check is recorded in the AI statement. The README is kept verbatim.
17. **`run_check.sh` character-sum step** checks only the final `PASS` token of each `yspan.py`
    line (not the individual (a)–(d) flags); the reproduction records the full lines.

18. **`excl.py ... droplast` comment.** The `excl.py` docstring/argv comment says that with
    `droplast` (dropping the last known class) "one class is then found". In the shipped
    enumeration order `known[-1]` is not normalised (k[0]=3 < 6): its normalised rotation is
    among the remaining 15 excluded classes, so the droplast model still has no feasible
    C0-invariant point (UNKNOWN in 45 s). The encoding is controlled instead by the witness
    check in `records/repro/negctl.py` (§9.4 of the paper): a normalised class removed from
    the exclusion list satisfies every constraint of the model.

19. **`README.md` / `notes` on the solver and counts.** The author's README says `full.log` was
    "written by an earlier version of the solver"; the re-run with the current code reproduces
    all 15 shipped lines and adds q=3,7,9 (INFEASIBLE). It also calls Theorem 1.2 "not new";
    the final paper attributes part (a) to [Bcoll, Theorem 6.5], the odd-q involution
    consequence to [Bcoll, Corollary 6.6], the even-q case to part (b), and proves part (b).
    The archive is kept verbatim.
20. **Software versions used in the reproduction** (recorded in `REPRO.md` §2): local machine
    Python 3.12.3, numpy 2.4.3, ortools 9.15.6755, scipy 1.17.1, sympy 1.14.0, gcc 13.3.0;
    machine A Python 3.14.4, numpy 2.5.5, ortools 9.15.6755, gcc 15.2.0; machine B Python
    3.12.15, numpy 2.5.5, ortools 9.15.6755, Apple clang 21.0.0.
