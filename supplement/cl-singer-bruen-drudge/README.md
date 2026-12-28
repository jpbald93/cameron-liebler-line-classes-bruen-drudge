# A characterisation of the Bruen-Drudge Cameron-Liebler line classes by a cyclic group of order (q^2+1)/2 -- supplement (Draft v2, 27 December 2026)

Paper: `paper/singer.pdf` (source `paper/singer.tex`).  Everything here was produced in two AI-assisted sessions for
Joshua Bald and has not been checked by an expert.

## What the paper says
* Theorem 1.1 (proved for every odd q; no computer step): a Cameron-Liebler line class of PG(3,q) with 0 < x < q^2+1 stabilised by
  a cyclic group of projectivities of order (q^2+1)/2 is a Bruen-Drudge class or the complement of one.  The classes stabilised by
  the subgroup C0 of a fixed Singer cycle are exactly the 4(q+1) classes BD^{+-}(Q) and their complements, Q one of the q+1
  elliptic quadrics that are the orbits of the subgroup of order q^2+1.
* Theorem 1.2 (not new; from J. Bald, "Collineations of Cameron-Liebler line classes of PG(3,q)", Zenodo 2026,
  doi:10.5281/zenodo.25496740): a subgroup H of a Singer cycle stabilising a class with 0 < x < q^2+1 has order coprime to q+1,
  and |H| divides x.
* Corollary 1.3: consequences for single elements whose order is divisible by a primitive prime divisor of q^4-1, and for the
  cases where q^2+1 (q even) or (q^2+1)/2 (q odd) is prime.
* Theorem 1.4 (proved): the class determines one quadric Q; its symmetric difference with its image under the involution of the
  group of order q^2+1 is Tan(Q), and it contains the tangent lines of Q as a Bruen-Drudge class does.
* Draft v1 proved Theorem 1.1 only under a rank condition checked by computer for q < 2000.  Draft v2 replaces that step by
  Section 6 (lines tangent to no quadric, a parity count, Weil's bound).  The old material is in `superseded/`.
  No new class is found.

## Files
* `code/gftab.c`, `code/gft.py`, `code/gf.py` -- finite-field tables.
* `code/pgm.py`, `code/census.py` -- model of PG(3,q) (points = Z/(q+1)(q^2+1)) and exhaustive enumeration of the classes
  invariant under the subgroup of index N of the Singer cycle (`census.py p k N [limit] [symm] [nomod] [rho=r]`);
  C0 is N = 2(q+1), the group of order q^2+1 is N = q+1.
* `code/parts.py`, `code/relaxed.py` -- the same with only part of the lines (T = lines tangent to two quadrics, Y = to none).
* `code/identities.py`, `code/structure_check.py` -- the identities of Sections 4 and 5, tested in the model.
* `code/jlines.py` -- Lemma 4.2 (the lines m(l,l'), their rays, no tangent quadric) and, on every class found by the
  enumeration, Lemma 6.1 (sum of w over every direction set Y).
* `code/yspan.py` -- Lemmas 6.2 and 6.3: the identity A = 2(q+1)q^2, the lower bound (q+1)^2 for the sum over the non-squares,
  and (q <= 31) the rank q+1 of the indicator functions of the direction sets.
* `code/excl.py` -- for a subgroup H of C0: is there an H-invariant class with given x and residue that is not C0-invariant?
  (Used for the proper subgroups of Problem 8.2; the runs for the middle parameter did not finish.)
* `code/bd_check.py` -- formula (5), Lemma 5.3 and the two forms of w, tested on every class found by the enumeration (q <= 11).
* `logs/` -- outputs: `enum_all.log` (all 4(q+1) solutions, q <= 13), `enum_all_first_run.log` (q = 11..19 complete; its q = 23
  entry reached the time limit and is NOT a complete enumeration), `enum_nomod.log` (no modular filter, q <= 11),
  `enum_symm_small.log`, `enum_symm_19_23.log`, `enum_symm_25_27.log`, `enum_symm_29.log`, `enum_symm_31.log` (normalised by
  rotations: complete for q <= 31; the last line of `enum_symm_25_27.log` is the header of a q = 29 run that was cut off), `parts_T_11_27.log`, `parts_T_29.log`, `parts_T_small.log`, `parts_Y_small.log`, `relaxed.log`,
  `identities.log`, `bd_check.log`, `jlines.log` (q <= 17), `yspan.log` (the 30 odd prime powers q <= 101), `full.log` (group
  of order q^2+1, odd q <= 49: no solution; written by an earlier version of the solver), `small.log` (subgroups of order 5 for
  q = 7 -- x = 25 not finished -- and of order 13 for q = 8), `sub17_q13.log` (subgroup of order 17 for q = 13: x = 17, 34 no
  solution, x = 51, 68 excluded; the run was cut off during x = 85), `sub17_q13_x85_rho0.log`, `sub17_q13_x85_rho8_excl.log`,
  `sub5_q7_x25_rho5_excl.log` (the middle parameter: none of these runs finished), `sub5_q8.log`, `sub5_q8_x25.log` (order 5 for q = 8: x = 10 no solution,
  x = 5, 15, 30 excluded, x = 20, 25 not finished).
* `superseded/` -- the rank condition of Draft v1 (Remark 8.1 of the paper): `spanning.c`, `spanning.py`, the two driver
  scripts, their logs, and the Draft v1 paper (`singer_v1.pdf`, `singer_v1.tex`).  Not needed for any statement of Draft v2.
* `notes/NOTES.md` -- working notes of both sessions, including the search records.
* `run_check.sh` -- quick check (about a minute); prints `QUICK CHECK: PASS`.

## Honest limits
* The proofs are written out in the paper and have been read only by their (AI) author.  The numerical checks test the
  identities and the lemmas for small q; they are not part of a proof.
* The exhaustive enumerations use the CP-SAT solver without proof certificates.
* The search of the literature (Section 9 of the paper) did not find the statement, which is not the same as the statement
  being new.  Drudge's thesis and the full text of the Bruen-Drudge paper could not be read.
