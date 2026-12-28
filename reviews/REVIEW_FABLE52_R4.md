**Verdict: minor revision** — I found no error in any numbered statement after checking the proofs line by line, but one proof sentence is false as written, one Problem is garbled, and several deposit records are stale or overstate what the controls show.

**F1 (minor) — Lemma 5.2, proof.** The sentence "since the sum of $q$ values each $\pm1$ is not $\pm1$ for $q>2$" is false: for odd $q$ such a sum can be $\pm1$, and here it is. The intended argument is that if $\eta\circ\mathrm N$ were constant on the line, the sum would be $\pm q\neq\pm1$. Separately, the evaluation $\sum_\mu\eta(\mathrm N(v+\mu z))=-\eta(\mathrm N(z))$ is the quadratic-polynomial character sum, which (P5) does not contain. Fix: replace the sentence by "a constant value would give sum $\pm q\ne\mp1$", and add the quadratic sum (non-zero discriminant) to (P5) with a reference, e.g. [LN, Theorem 5.48].

**F2 (minor) — Problem 8.2.** The parenthesis "(the modular equality leaves only $\rho\in\{4,5\}$ at $x=25$, interchanged by complementation; …)" concerns $q=7$ but sits inside the $q=13$, $r=17$, $x=85$ clause. I confirmed $\rho\in\{4,5\}$ for $q=7$, $x=25$; for $q=13$, $x=85$ NOTES gives residues $0,1,7,8$. Also, for $q=13$ only $r=17$ is discussed, and the order-5 subgroup of $C_0$ was not searched at all. Fix: move the parenthesis into the $q=7$ clause, and state that $r=5$ at $q=13$ is entirely open.

**F3 (minor) — §7, §9.2, Problem 8.2, §11: "in agreement with [B25]".** As recorded, [B25, Theorem 1.1] lists the $x=25$ classes of $\mathrm{PG}(3,7)$ with non-trivial stabiliser up to equivalence. It does not by itself say that the non-Bruen–Drudge ones admit no element of order 5. The paper's only other evidence is a single uncertified CP-SAT INFEASIBLE on machine A, where the shipped run of the same command ended UNKNOWN. Fix: add the one-line argument from [B25] — give the stabiliser orders of the D and CP classes and note 5 does not divide them, using Corollary 1.3(a) since 5 is a primitive prime divisor of $7^4-1$ — or drop "in agreement with". A repeat of the run on machine B would also help.

**F4 (minor) — §9.4, `negctl.py`, `negctl.log`: exclusion-encoding control.**
- "`excl.py … droplast` … leaves the model infeasible" is not established. Infeasibility of that model is equivalent to the very claim under test, and the solver returned UNKNOWN in 45 s.
- §9.4 omits that CP-SAT on the witness model also returned UNKNOWN (30 s). The solver has therefore never been shown to find a planted solution in this encoding; only an algebraic feasibility check was done.
- That check is on a re-built model in `negctl.py`, not on `excl.py` itself.
- `compare_logs.py` hard-codes INFEASIBLE as the required machine-A outcome for this run, which differs from the shipped outcome. `ALL_STAGES_PASS` therefore encodes a post-hoc expectation.

Fix: state all of this in §9.4, and replace "leaves the model infeasible" by "cannot free a known class". Ideally run the witness model to completion so the solver returns the witness.

**F5 (minor) — §9.1 and `STATEMENT_SHEET.md`.** §9.1 says the three records carry "final-text reconciliation sections". `STATEMENT_SHEET.md` has none and is stale against the r4 text:
- Remark 8.4 row says "a complement at $q=3$"; the paper says this is "not asserted".
- Problem 8.2 row says the searches and [B25] "settle the case"; the paper hedges this as uncertified.
- Remark 8.1 row uses "A" where the paper uses $B$.
- Eq. (3) row uses $\varepsilon$ where the paper uses $\omega$.
- Theorem 1.2 row says the consequences are "cited [Bcoll, Corollary 6.6]"; for even $q$ they come from part (b).

Fix: reconcile the sheet or correct §9.1.

**F6 (minor) — `LAYER13_BLIND.md`, `LAYER14.md`.**
- LAYER13's reconciliation lists only round-1 edits and concludes "All 20 numbered statements … remain as restated blind". Rounds 2–3 changed statements: Lemma 5.2 was strengthened, Remark 8.4 gained point counts and the "odd $q>3$" assertion, Problem 8.2 was reworded, and Theorem 1.4 gained the fixed-form clause. None of these were restated blind. Fix: say so.
- LAYER14 has two "Final-text reconciliation" headings, the first a placeholder.
- LAYER14's change list ends "Everything else verbatim in content", which is no longer true (Lemma 4.1 ellipticity, Lemma 5.4 ending, (P3) proof, Remark 8.4).

**F7 (minor) — `NUMBERS.md`, `SUPPLEMENT_ERRATA.md`, `REPRO.md`.**
- NUMBERS §9 says "droplast class satisfies the full exclusion model". This contradicts `negctl.log` and errata §18: the witness is normalised index 6, and droplast drops a non-normalised vector.
- Errata §7 quotes the paper as saying "exactly four A seem to fail"; the paper now says four $B$ "have rank $q-1$ modulo the primes tried".
- Errata §3 still says $x=25$ ($q=7$) is "not settled", against the INFEASIBLE re-run.
- Errata §6 gives `sub5_q8_x25.log` as 300 s (2 × 150 s). REPRO's heavy row and NUMBERS compare the 3000 s run with the same file name, and §7 says "25 minutes for each of the two residues". State which shipped file holds which run.
- REVIEW_TRIAGE (R1, Opus F12) names `frozen_revision_final.txt`; the pin is `frozen_revision_r4.txt`.
- The title block points to `records/frozen_revision_r1.txt` for the supplement's full hash while the text is pinned in r4; confirm the pointer.

**F8 (minor) — `REPRO.md` §2 and `run_suite.sh`, order-17 stage.** REPRO says "The commands and limits below are those actually run". The same table, and the script comment, say the machine runs used the loop `census.py 13 1 140 2000 symm` stopped by hand after $x=68$, not the `xonly=` commands in the deposited script. So the deposited script is not the one that produced the compared output for this stage. Fix: re-run with the deposited commands, or drop "those actually run" for this stage.

**F9 (minor) — §7 against `parts.py` and `relaxed.py`.** `parts.py` calls `pgm.solve` with defaults. The T and Y runs therefore also use the Gavrilyuk–Metsch residue filter, the range $0\le k\le k_{\max}$ and the normalisation, not only "the total-weight equation". `relaxed.py` includes the total-count equation too, whereas the text reads as "two-tangent lines alone". Fix: state both; only the $q\le9$ relaxed runs are free of the residue filter.

**F10 (minor) — §9.4.** "the redundant quadratic identity … gives the same solution counts" was run for $q=3,5,7$ only (`negctl.log`). Give the range.

**F11 (minor) — notation.**
- Lemma 4.1's proof uses "take $w=vt$" with $t\in K$, while $t=-e\,l'^2$ is fixed in the statement.
- $T$ denotes the torus $T_2$, the sets $T^\pm(Q)$, the sum $T$ in Lemma 6.2 and the pattern type `T`.
- $\kappa$ (Lemma 4.2) and $\kappa_0$ (§4) are unrelated.
- $N$ is the norm, the field size in (P6) and the orbit count.
- In §7, "looping over every second point $e\ne\langle1\rangle$" reads as "alternate points"; say "every point $e\neq\langle 1\rangle$ as second point".

Fix: rename the local $t$ and the sum $T$.

**F12 (informational) — Remark 6.4 and §9.2.** `yspan_exact_small.py` is cited, but only its log was supplied for review. The values 32 and 48 and the bounds 16 and 36 agree with `yspan.log`.

**F13 (informational) — §9.2, "two independent machines".** REPRO distinguishes the local machine from machines A and B, and NUMBERS says "three machines". All are run by the same operator from the same deposit. "Two further machines" would be more accurate than "independent".

**F14 (informational) — `GATE.md` timing.** The disclosure says the gate was frozen "before the reproduction runs". The concordance says the runs started at 02:56Z and the verdict text was written 03:05–03:10Z. Only the claim sheet (02:50Z) precedes the runs. The concordance covers this; the header sentence should be read with it.

**F15 (informational) — Acknowledgements and front matter.** The canonical paragraph says the assistant wrote "the Lean proofs" and that the author checked statements "against its informal counterpart", in a paper with no formal statements. The scope sentences neutralise this. The supplement README still says the proofs were "read only by their (AI) author". The triage records these, and the "Final version" token, as declined under the house rule; I note it only.

**Checked, no issue.**

(A) Mathematics:
- Lemma 3.1: sign and $q\equiv-1\pmod r$ are right.
- Theorem 1.2(a),(b): the gcd facts, the semiregular action on $\Sigma$, the $C/C_0$ consequences, and the order $(q+1)^2$ of $T_2$.
- Lemma 3.2: $r\mid q^2+1$, order 4, lift of order $r$, single degree-4 factor, centraliser, uniqueness, conjugacy.
- Corollary 1.3(a)–(c): $q^2+1$ is a primitive prime divisor for even $q$ including $q=2$; both $q$-lists verified up to 31 and against the Fermat primes.
- §4 model: orders of $C$ and $C_0$, $\nu(a_0)=\eta_0$, the count $2(q+1)$ of rays, eq. (3), the bijections to $S_0$ and $S_1$.
- Lemma 4.1: ray counts, tangency, non-degeneracy, point count.
- Lemma 4.2: $\kappa\ne0$ via $\mathrm N(s/t)$ a non-square, at most two $\gamma$, the construction of $b$.
- Eq. (4); Lemma 5.1 including the four-line count $2\sum u=2q$; both identities of Lemma 5.2; the count in Lemma 5.3.
- Lemma 5.4: both cases; $(q+1)/2>(q-1)/2$ holds for $q=3$.
- Theorem 1.4: all four line types for Radon inversion, and part (b).
- Lemma 6.1: the parity $c_3$.
- Lemma 6.2: diagonal terms $2(q+1)(q^2-1)$ and $-2(q+1)$, the Möbius step, $A=2(q+1)q^2$, the Weil bound $2q$ on $(q+1)(q-1)$ pairs, $\mathcal S(0)=0$, and $\tfrac12(A-T)\ge(q+1)^2$.
- Lemma 6.3, and Theorem 1.1 ($w_*$ sums, both cases, distinctness).
- Remark 8.4: all six $n_P$ values, and coincidence only at $q=3$.
- Prime-power and characteristic-3 cases raise nothing special.
- Lemma 3.1 carries its own proof, so nothing depends on the unrefereed [Bcoll] beyond attribution.

(B) Prose against code and logs:
- All §7 counts, ranges and times match the shipped logs: $q+2$; $4(q+1)$ for $q\le19$; nomod for $q\le11$; T for $q\le29$ with $(q+1)^2$ patterns; 12579; 30 and 13 prime powers; $2(q+1)$ each; 15 `full.log` entries with $q=3,7,9$ missing; 839 s and 1062 s.
- The modular exclusions at $q=7$ ($x=15,20$), $q=8$ ($x=5$) and $q=13$ ($x=51,68$) were recomputed by hand and agree.
- The total-weight and `quad` identities are algebraically correct.
- The $k_0=\max$ counting argument (2 and $q$ rotations) is correct.

(C) Verification record:
- 58/59 hashes, seven steps, and the timings agree with REPRO.
- `indep_bd.py` does what §9.3 says: prime $q$ only, complete branching, exact acceptance, numerical pruning. Its logs give $4(q+1)+2$ solutions with matching distributions.
- §9.5 and §9.6 are accurate.

(D) Numbering: twenty numbered statements, equations (1)–(5), sections 1–11 and 9.1–9.6; no duplicate, every in-paper reference resolves. The only disagreements are in the records (F5–F7).

(E) Prior art: the paper's scoping follows the gate as amended by the concordance (Theorem 1.2 partial; part (a) = [Bcoll, 6.5]; part (b) elementary). The claimed list is a subset of the NONE-FOUND rows, with the omissions explained. Counts in §10 match SCOUT, and coverage limits are stated.

(F) Presentation: abstract about 215 words, no citations; every reference is cited and every citation listed; British spelling; no host names.

(G) Limits: §11 states plainly the limits on proofs, CP-SAT certification, Lean and peer review.