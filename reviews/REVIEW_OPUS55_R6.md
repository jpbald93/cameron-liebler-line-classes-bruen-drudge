**Verdict: minor revision.** The mathematics of §§2–6 holds as stated; I found no false numbered statement. The remaining defects are one unsupported step in (P3), several false or stale sentences in the verification record, and presentation conflicts.

**(A) Mathematics.** Checked: Lemma 3.1 (sign of the congruence, $q\equiv-1$), Theorem 1.2 (a)/(b) and the $C$/$C_0$ consequences, Lemma 3.2, Corollary 1.3 including both $q$-lists, the §4 model and (3), Lemmas 4.1–4.2 ($\kappa\neq0$ via $\mathrm N(s/t)$, at most two $\gamma$, choice of $b$), (4), Lemmas 5.1–5.4 (four-line count, norm sum $-\eta(\mathrm N(z))$, count over the $q-1$ lines, $P_1$ having $(q+1)/2>(q-1)/2$ points), the proof of Theorem 1.4 (the three kinds of lines for (P4)), Lemma 6.1 ($c_3$), Lemma 6.2 ($A=2(q+1)q^2$, the Weil hypotheses, $(A-T)/2\ge(q+1)^2$), Lemma 6.3, Theorem 1.1 ($w_*$, both cases, distinctness), Remark 6.4, Remark 8.4 (all six comparison values; the coincidence occurs only at $q=3$). No error found beyond F1–F3.

1. **F1 (minor) — §2 (P3).** The phrase "each tangent line has its $q$ off-points of one sign, so the $q(q^2+1)$ points off $Q$ split equally" needs a further fact.
   - The double count through the tangents only works if every point off $Q$ lies on the same number of tangent lines. That number is $q+1$, but the text never states it.
   - The claim $\sum_P\eta(\Phi(P))=0$ is used for the parameter $(q^2+1)/2$, so the gap matters.
   - Fix: add "every point off $Q$ lies on exactly $q+1$ tangents (its tangent cone)". Alternatively, count directly: the nonzero values of an elliptic form are equidistributed between squares and non-squares.

2. **F2 (informational) — Lemma 4.1 proof.** The sentence "$s+\mu_1t\in F(s+\mu_2t)$ with $\mu_1\ne\mu_2$ would force $\mu_1=\mu_2$" is circular as written.
   - Fix: "since $s,t$ are $F$-independent, $\langle s+\mu_1t\rangle=\langle s+\mu_2t\rangle$ forces $\mu_1=\mu_2$; distinct directions give distinct rays."

3. **F3 (informational) — Lemma 3.2 proof.** The text says the characteristic polynomial "is a single degree-4 irreducible factor" without saying why.
   - Missing step: a degree-4 product of factors of $X^r-1$ is either $(X-1)^4$ or one quartic. The first is excluded because $A_1\ne1$ is semisimple.
   - Fix: add that clause.

**(B) Prose versus code.** Checked the §7 descriptions against `pgm.py`, `census.py`, `parts.py`, `relaxed.py`, `identities.py`, `structure_check.py`, `jlines.py`, `yspan.py`, `bd_check.py`, `excl.py` and `gftab.c`. Checked the numbers against the logs and NUMBERS.md: $q+2$ for $q\le31$, $4(q+1)$ for $q\le19$, nomod $q\le11$, T $q\le29$, relaxed $q\le9$, 12579, yspan 30 values of $q$ with rank for $q\le31$, the group-$C$ gap disclosed, the subgroup and middle-parameter statements. No issue beyond F4.

4. **F4 (informational) — §7 / §9.2, middle parameter.** The same command `excl.py 7 1 80 25 5 3000 1` ended UNKNOWN at 3000 s in the shipped run and INFEASIBLE at 2410 s on machine A.
   - The text already hedges this as "uncertified".
   - Still, the $q=7$ conclusion in Problem 8.2 and §11 rests on a single non-deterministic solver outcome.
   - Fix: state the non-reproducibility explicitly next to the claim, or omit the conclusion and cite [B25] only.

**(C) Verification record.**

5. **F5 (minor) — §9.1.** "the reports arrived between 11 s and 6 min after dispatch" is false by REVIEW_TRIAGE.
   - Fable r1: 03:28:05 → 03:36:21, about 8 min. Fable r5: 04:49:40 → 04:58:36, about 9 min.
   - Separately, reports arriving 11–42 s after dispatch cannot reflect line-by-line checking. The blind restatement was also made by one of the reviewing families.
   - Fix: correct the range. State plainly that the automated reviews and the blind restatement are not independent of each other and are of limited depth.

6. **F6 (minor) — §9.2.** "Every computation claimed in §7 was then re-run … with the commands … recorded" overstates what was run.
   - For the order-17 stage the deposited `run_suite.sh` (four `xonly` runs) is not what was executed, so that path of the driver is untested.
   - `yspan_exact_small.py` (Remark 6.4) and `negctl.py` are not in the suite, and the text does not say where they were run.
   - The driver's completion check greps `Traceback|UNEXPECTED|MODEL_INVALID` but omits `Error`, which the comparator checks.
   - Fix: run the deposited driver as shipped, or say it was not; record where the exact Remark 6.4 script ran; align the token lists.

7. **F7 (minor) — records.** Several deposit records are stale or wrong:
   - SUPPLEMENT_ERRATA §20 points to "REPRO.md §6", which does not exist; the versions are in §2.
   - REVIEW_TRIAGE says "the text was frozen as r4 (`records/frozen_revision_r6.txt`)".
   - LAYER15's final reconciliation and SCOUT §2 quote "Theorem 1.2 is only partly new", wording no longer in the final §1.
   - STATEMENT_SHEET cites `structure_check.py` as a check of Lemma 5.1, but that program tests tangency types, not the parity statement.
   - Fix: correct each of these.

8. **F8 (informational) — GATE.** The C17 relies-on cell and the C2 verdict were changed after the freeze. This is disclosed in the concordance; no further action needed beyond keeping that disclosure.

**(D) Numbers and statement apparatus.** Checked: all 20 numbered statements, equations (1)–(5) and §§1–11/9.1–9.6 resolve; no duplicate or stale numbers; the in-text numbers match NUMBERS.md. No issue.

**(E) Prior art and novelty.** Checked: the "what is claimed" sentence matches the gate's NONE-FOUND contribution rows. The attribution of Theorem 1.2(a) to [Bcoll, Thm 6.5] and of the odd-$q$ consequence to Cor. 6.6 is accurate. The search counts and coverage limits match SCOUT. No issue.

**(F) Consistency and presentation.**

9. **F9 (minor) — Acknowledgements.** The paragraph contradicts itself and the paper.
   - It says the assistant "was used to write the Lean proofs" and "Every formalised statement is checked by the Lean kernel".
   - The same paragraph, and §9.6, state that no result of this paper is formalised.
   - Fix: delete the Lean sentences for this paper, or confine them explicitly to other works. Remove the version token "Final version" per the remit.

10. **F10 (minor) — Lemma 5.2 proof, notation.** The proof uses "$\sum_{u}\eta(u^2-D)$" with summation variable $u$, while $u$ is the weight function throughout §§4–6. The r6 rename introduced this clash.
    - Other overloads: $\kappa$ (also $\kappa_0$), $\eta_0$ (element) next to $\eta$ (character).
    - Fix: rename the summation variable to $y$.

**(G) Limits.** Checked: §11, §9.5 and §9.6 state the uncertified solver use, the finite range of the computations, the absence of Lean, and the preprint status of [Bcoll] and [B25]. No issue beyond F4.

**(H) Other.**

11. **F11 (informational) — §1, torus sentence.** The claim that $T_2$ "stabilises only the empty set and the set of all lines" is an unnumbered result. It follows only because $K_0\le T_2$.
    - Fix: state it as a remark with that one-line reason, or drop it.