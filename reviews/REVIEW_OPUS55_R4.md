**Verdict: minor revision.** The mathematics of §§2–6 checks out line by line. The remaining defects are one garbled open-problem statement, a few overstated sentences in the controls and computation descriptions, stale or inconsistent deposit records, and some presentation conflicts.

**F1 (minor) — Problem 8.2, last parenthetical.**
- The parenthetical reads "(the modular equality leaves only $\rho\in\{4,5\}$ at $x=25$, interchanged by complementation; classes with $x=85$ exist, the $C_0$-invariant examples; …)".
- It sits inside the $q=13$, $r=17$, $x=85$ discussion but gives the residues of the $q=7$, $x=25$ case.
- The residues actually relevant at $q=13$, $x=85$ are never stated. By NOTES.md they are $\{0,1,7,8\}$; the $C_0$-invariant classes have $\rho\in\{7,8\}$, and complementation reduces the search to $\rho\in\{0,8\}$, which are the two runs reported.
- A reader cannot reconstruct the $x=85$ search space from the text.
- Fix: move the $\rho\in\{4,5\}$ clause to the $q=7$ sentence. For $q=13$ state "allowed residues $0,1,7,8$; complementation leaves $0$ and $8$; the $C_0$-invariant classes have $\rho\in\{7,8\}$."

**F2 (minor) — §9.4, exclusion control.**
- The text says "`excl.py ... droplast` … leaves the model infeasible and returns UNKNOWN in 45 s".
- Infeasibility of that model is not established. Dropping a non-normalised vector leaves the model equivalent to the full exclusion model. That model's infeasibility rests only on the single uncertified 2410 s run; the shipped run of the same command ended UNKNOWN.
- The positive control also failed at solver level: CP-SAT returned UNKNOWN in 30 s on a model known to be feasible. The encoding is therefore validated only algebraically.
- Fix: say "leaves a model equivalent to the full exclusion model (solver: UNKNOWN in 45 s)". Add that the witness model's feasibility was checked algebraically, while CP-SAT did not find the witness within 30 s.

**F3 (minor) — §7 "Identities", `structure_check.py`.**
- "by looping over every second point $e\ne\langle1\rangle$" reads as "every other point".
- The code loops over all $e\in\{1,\dots,M-1\}$, each taken as the second point of the line through $\langle1\rangle$.
- Fix: "looping over every point $e\neq\langle1\rangle$, taken as the second point of the line through $\langle1\rangle$ and $e$".

**F4 (minor) — Lemma 4.1, proof.**
- The quadric type list ("a cone has $q^2+q+1$, …, a conjugate plane pair $q+1$") is incomplete. It omits the double plane, a line, and a single point.
- The list is also redundant, since nondegeneracy has just been shown, and an elliptic or hyperbolic quadric is then decided by the count.
- "take $w=vt$" reuses $t=-e\,l'^2$ from the statement.
- Fix: drop the list ("a nondegenerate quadric of $\mathrm{PG}(3,q)$ with $q^2+1$ points is elliptic") and rename the auxiliary element, e.g. $w=v\tau$.

**F5 (minor) — Remark 8.1.**
- The remark prints an explicit sign formula $\vartheta(\langle s\rangle)=\dots$ together with "the derivation … is a direct calculation not carried out here".
- An underived formula in the text invites citation as if it were proved.
- Fix: delete the formula (the remark is superseded), or label it explicitly as unverified and observed only in the computations.

**F6 (minor) — §1, paragraph after Theorem 1.2.**
- "The same argument shows that the torus $T_2$ … stabilises only the empty set and the set of all lines" is asserted without proof.
- It is not listed among cited or claimed statements in §1 or §10.
- Fix: add one line. $T_2\supseteq K_0$, so Theorem 1.2(a)'s argument (Lemma 3.1 applied to an element of prime order $r\mid q+1$ in $K_0$) applies. Then list it with Theorem 1.2 in §10.

**F7 (minor) — Remark 6.4.**
- "the smallest value of the sum over the characters $\psi$ is 32" misdescribes the quantity.
- It is the minimum over $\psi$ of $\sum_{z\ \text{non-square}}|\mathcal S(z)|^2$.
- Fix: reword to "the minimum over admissible $\psi$ of the left side of Lemma 6.2".

**F8 (minor) — deposit records, stale or inconsistent with the final text.**
- STATEMENT_SHEET, row Remark 8.4, says "a complement at q=3". The paper says "the case $q=3$ … is not asserted here".
- STATEMENT_SHEET, row Problem 8.2, says "[B25] settle the case". The paper says uncertified CP-SAT plus an unrefereed preprint.
- STATEMENT_SHEET still writes $\varepsilon l'$ in eq. (3); the paper uses $\omega$.
- SUPPLEMENT_ERRATA §7 quotes the paper as saying "exactly four A seem to fail"; the current text has "four $B$ have rank $q-1$ modulo the primes tried". The same item states the pairing as $A'\leftrightarrow q-A'$, contradicting §13 ($q+1-A'$).
- SUPPLEMENT_ERRATA §3 says $x=25$ "is not settled". This contradicts §9.2 and §11 after the INFEASIBLE re-run.
- REVIEW_TRIAGE r1 (Opus F12) names `records/frozen_revision_final.txt`; the title block pins `frozen_revision_r4.txt`.
- Fix: reconcile these rows with r4.

**F9 (minor) — front matter and acknowledgements (house format).**
- The title line carries a version token ("*Final version, 2026-12-28.*"), which the remit forbids.
- The AI paragraph says the assistant "was used to write the Lean proofs" and that "Every formalised statement is checked by the Lean kernel". In a paper with no Lean content this is confusing, even with the scope sentence.
- These were declined earlier as house-checker requirements. The conflict with the stated rules remains and should be resolved editorially rather than by repeated declining.

**F10 (informational) — §9.3.**
- The independent program identifies the $4(q+1)$ solutions only by their $n_P$ distributions and parameter. It does not check that they are $\mathrm{BD}^\pm(Q)$ or complements.
- That identification comes from `bd_check.py`, which shares the shipped model.
- Fix: make this explicit in one clause.

**F11 (informational) — Problem 8.2 / §11.** The $q=7$ case depends on an uncertified CP-SAT INFEASIBLE whose outcome differed between runs (UNKNOWN at 3000 s shipped, INFEASIBLE at 2410 s re-run). The text says so; no change is needed beyond F1.

**Category summaries:**
- Checked (A): Lemma 3.1 sign ($\chi\equiv x-\rho$ via $q\equiv-1$); Theorem 1.2(a),(b) and the $C$/$C_0$ consequences ($\gcd(q^2+1,q+1)\in\{1,2\}$).
- Checked (A): Lemma 3.2 (lift of order $r$, centraliser $F[A_1]^*$, conjugacy, Zsigmondy without exceptions for $n=4$); Corollary 1.3 and both $q$-lists.
- Checked (A): eq. (3); Lemma 4.1 ray counts and tangency; Lemma 4.2 ($\kappa\neq0$ via the norm, at most two $\gamma$, choice of $b$).
- Checked (A): eq. (4); Lemma 5.1 four-line cover; Lemma 5.2 including the $-\eta(\mathrm N(z))$ sum; Lemma 5.3 count $\frac{q-1}2(q-w(o))$; Lemma 5.4 both cases.
- Checked (A): eq. (5) with all three line types; Lemma 6.1 parity; Lemma 6.2 ($A=2(q+1)q^2$, diagonal $T$ term $-2(q+1)$, Weil bound $2q$ with root multiplicities, $(A-T)/2\ge(q+1)^2$); Lemma 6.3.
- Checked (A): Theorem 1.1, both $w_*$ cases and the $2\chi_{\mathrm{Ext}}+\chi_{\mathrm{Tan}}$ step; Remark 8.4 counts, including the $q=3$ coincidence $10=(q+1)(q+2)/2$. No other mathematical issue.
- Checked (B): §7 against code and logs (pattern counts, $q+2$ counting argument, residues, $k_0=\max$, `quad`, T/Y classification, yspan domains, full.log gap disclosed, timings). No issue beyond F3.
- Checked (C): hashes, comparator scope, two-machine claims, heavy runs on machine A only, non-re-run list, §9.6. No issue beyond F2 and F10.
- Checked (D): numbering and cross-references resolve; NUMBERS.md agrees with the text. No issue beyond F8.
- Checked (E): §10 matches the gate with its concordance (C2 `EXISTS-PARTIAL`); the "what is claimed" sentence lists exactly the claimed `NONE-FOUND` rows. No issue.
- Checked (G): limits, absence of Lean, uncertified CP-SAT and preprint status are all stated plainly. No issue.