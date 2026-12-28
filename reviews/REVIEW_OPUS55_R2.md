**Verdict: minor revision.** The mathematics of §§3–6 checks out line by line. The defects are one false count in Remark 8.4, one overstated computational claim that contradicts §11, attribution and wording imprecisions, a contradictory AI/Lean paragraph, and stale audit records.

**Findings**

**F1 (minor) — Remark 8.4.** The text says "at the other $q^2$ points of $Q$ the number $n_P$ stays $q^2+(q+1)/2$". This is false.
- Each $P\in Q\setminus\{R\}$ lies on exactly one removed line, the secant $PR$.
- $P$ lies on no added line, because the added lines lie in $\pi$ and $\pi\cap Q=\{R\}$.
- So $n_P$ drops to $q^2+(q+1)/2-1$. For $q=7$ that is $52$, not the BD value $53$ seen in `enum_all.log`.

The claim is incidental, but it is a wrong statement in a numbered remark. Fix: write "drops to $q^2+(q-1)/2$". The statement $n_R=(q+1)/2$ is correct.

**F2 (major) — §9.2 versus §7, §9.5 and §11 (the $q=7$, $x=25$ exclusion run).**
- §9.2 says the INFEASIBLE re-run "settles that case: every class invariant under the subgroup of order 5 is $C_0$-invariant".
- §11 says "the middle parameters are not settled", and §7 lists $x=25$ for $q=7$ among the runs that "were not settled".
- The same command with the same 3000 s limit returned UNKNOWN in the shipped log. The new result is a single, uncertified CP-SAT run on one machine (§9.5 itself says CP-SAT runs carry no certificates).
- Only $\rho=5$ was run. Reaching "every class" also needs $\rho=4$ by complementation and the other $x$ values from `small.log`, and none of this is stated.

The paper therefore both asserts and denies a computational result, and turns an uncertified solver status into "settles". Fix:
- Say "consistent with [B25]; uncertified CP-SAT INFEASIBLE for $\rho=5$ (the shipped run of the same command ended UNKNOWN)".
- Spell out the complement and other-$x$ argument.
- Make §§7, 9.5 and 11 agree.

**F3 (minor) — §1, Theorem 1.2 header and "What is and is not claimed".** Two attribution problems:
- The theorem is headed "([Bcoll, Theorems 6.2 and 6.5, Corollary 6.6])", and the text says "Theorem 1.2 is not new". Yet the gate concordance reclassifies it `EXISTS-PARTIAL`, and part (b) for arbitrary $H$ is proved here, not taken from [Bcoll].
- The text says the consequence for $C$ "uses [Bcoll, Corollary 6.6]", but the printed proof gets it from (a) via Lemma 3.1 with $r=2$.

Fix:
- Head the theorem "(part (a): [Bcoll, Theorem 6.5])".
- Replace "is not new" by "is only partly new: …".
- Align the $C$-consequence sentence with the printed proof.

**F4 (minor) — Proof of Corollary 1.3 (b), (c).** Both parts pass from "$|G|$ divisible by a prime $p$" to "an element of order $p$" without saying so. This is Cauchy's theorem; LAYER14 records it, but the paper does not. Fix: add "by Cauchy's theorem" to both parts.

**F5 (minor) — Remark 8.1.** The sentence "The programs and logs are kept in the supplement (`superseded/`); the condition is not needed any more, but whether it always holds is open." is printed twice. Fix: delete one copy.

**F6 (minor) — Acknowledgements and use of AI.** The paragraph is internally inconsistent:
- It says the assistant was used "to write the Lean proofs" and that "Every formalised statement is checked by the Lean kernel", but this paper has none.
- It states twice that no numbered result is formalised.
- The supplement README says the proofs "have been read only by their (AI) author" and were "not checked by an expert". The paper says "The author reviewed the paper, checked each numbered statement … by hand".

Fix:
- Drop the Lean sentences.
- Reconcile the hand-check claim with the README, or record in `SUPPLEMENT_ERRATA.md` that the README predates the author's check.

**F7 (minor) — Notation.** Several symbols are overloaded:
- $\epsilon\in K$ versus the sign $\varepsilon$ and $\varepsilon_o$.
- $\nu=\mathrm N_{K/L}$ versus the summation variable $\nu$ in (P5).
- $M$ as the incidence matrix versus "$\rho M$", the number of points, in §7.
- $\kappa_0$ in §4 versus $\kappa$ in Lemma 4.2.
- The spread line $a$ versus the linear forms $a_d$ and the element $a_0$.

Fix: rename, for example the element of $K$ to $\omega$, the (P5) summation variable to $\lambda$, and §7's $M$ to $|\mathrm{PG}(3,q)|$.

**F8 (informational) — §7, middle parameters.** The phrase "runs of 50 minutes for each residue" is inaccurate. Each exclusion run covered a single residue: $\rho=0$ by census and $\rho=8$ by `excl.py` for $q=13$, and only $\rho=5$ for $q=7$. Fix: list the residue of each run.

**F9 (informational) — §7, enumeration.** For $11<q\le31$ the classes are identified only through $n$-value distributions, which do not by themselves pin down the BD classes. This is disclosed, but the abstract's "confirmed by an exhaustive computer enumeration for $q\le31$" should carry the same qualifier.

**F10 (minor) — Deposit records.** Some audit records no longer match the paper:
- LAYER14 row 17 describes a proof of the $O=\emptyset$ case of Lemma 5.4 ("$u^-=0$ ⇒ $C$ stabilises $\mathcal L$ ⇒ $x\in\{0,q^2+1\}$"). The printed proof instead uses the parity contradiction ($u^-$ odd).
- LAYER15 row 1 quotes sentences ("What is new in this paper is Theorem 1.1…", "which is not a claim that they are new") that are not in the current text.

Fix: reconcile both records with the final text.

**F11 (informational) — Header.** "Final version, 2026-12-28", "frozen_revision_r1" and the README's "Draft v2" are version tokens, contrary to the stated house rule. Fix: remove them from the paper text.

**F12 (informational) — `pgm.py`.** The `check_class` docstring says it "returns the number of class lines". It returns the count of positive base-line tests over one $H$-period. The paper (§9.4) handles this correctly; consider recording it in `SUPPLEMENT_ERRATA.md`.

**Category checks with no further issue**
- (A) Checked: Lemma 3.1 (sign of $q\chi\equiv\rho-x$), Theorem 1.2(a)(b) and the $C$/$C_0$ consequences, Lemma 3.2 (Zsigmondy has no exception for $n=4$; centraliser; conjugacy), and both $q$-lists. Also checked: §4 model, eq. (3), Lemmas 4.1–4.2 ($\kappa\ne0$, $\gamma$ versus $-\gamma$, the choice of $b$), eq. (4), and Lemmas 5.1–5.4 including the $(q-1)/2$ counts. Also checked: eq. (5), $Q_o$ elliptic by point count, Lemma 6.1 parity, Lemma 6.2 ($A=2(q+1)q^2$, $T$ bound, $(A-T)/2\ge(q+1)^2$), Lemma 6.3, and Theorem 1.1 (both forms of $w_*$, distinctness). No further issue.
- (B) Checked: the model, equation per pattern, modular filter, $k_0=\max$, `quad`, T/Y classification, `yspan`, `bd_check`, `excl` exclusion indexing, and all §7 numbers against the logs and NUMBERS.md (including `full.log` lacking $q=3,7,9$, as disclosed). No issue beyond F2, F8 and F9.
- (C) Checked: hashes, `run_check.sh`, the two-machine comparison, the scope of the independent re-implementation ($q=3,5,7$, prime $q$ only, shared model, numerical LP pruning), and the controls. No issue beyond F2.
- (D) Checked: every numbered statement, equations (1)–(5) and sections 1–11 resolve and are uniquely numbered. No issue beyond F5 and F10.
- (E) Checked: the scope of §10 against the gate and the search counts. No issue beyond F3.
- (G) Checked: §§9.5, 9.6 and 11 state the limits plainly. No issue beyond F2.