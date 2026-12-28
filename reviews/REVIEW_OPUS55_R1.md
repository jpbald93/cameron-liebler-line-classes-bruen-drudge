**Verdict: minor revision.** I re-derived the mathematics of §§3–6 line by line and found it correct; the defects are presentational gaps in two proofs, an over-broad attribution, inaccurate descriptions of some computations, and inconsistencies in the verification records.

**F1 (minor) — §1, Theorem 1.2 attribution; §10/gate row C2.** The section says "Theorem 1.2 is not new ([Bcoll] …)", and the gate classes it `EXISTS-FULL` via [Bcoll, Thm 6.2, Thm 6.5, Cor 6.6].
- As quoted in SCOUT §2, [Bcoll, Thm 6.2] gives only $r\mid x$ for a single element of *prime* order $r$ with $\mathrm{ord}_r(q)=4$.
- Part (b) states $|H|\mid x$ for every $H\le S$ with $\gcd(|H|,q+1)=1$. This includes prime-power and composite orders, which the cited results do not give.
- Part (b) is proved in §3 by the semiregular-action argument, so the result stands.
- The trouble is that the novelty bookkeeping both disclaims and credits elsewhere something that [Bcoll] does not contain.
- Fix: write "Part (a) is [Bcoll, Thm 6.5, Cor 6.6]; for $|H|$ prime, (b) is [Bcoll, Thm 6.2]; the general form of (b) is proved in §3." Adjust gate row C2 accordingly (EXISTS-PARTIAL for (b)).

**F2 (minor) — §3, proof of Corollary 1.3(b),(c).** The proof of (c) says "An element of order $(q^2+1)/2$ generates…". The hypothesis, however, is only that $|G|$ is divisible by the prime $(q^2+1)/2$. The step from that to the existence of such an element is Cauchy's theorem. The same tacit step occurs in (b) for the prime $q^2+1$. Fix: insert "By Cauchy's theorem, $G$ contains an element of order …" in both parts.

**F3 (minor) — §4, Lemma 4.1 proof.** The proof says "There are $q+1$ such lines through $\langle l\rangle$". To conclude that these are *all* the tangent lines of $Q_d$ at $\langle l\rangle$, two further facts are needed:
- $\langle l\rangle\in Q_d$, which holds because $[l^2]$ lies on $d$;
- an elliptic quadric has exactly $q+1$ tangent lines at a point, namely the lines of the tangent plane through it.

Neither is stated. Fix: add one sentence giving both facts.

**F4 (minor) — Remark 6.4.** The remark says "the last step uses only the lines of Lemma 4.2, the spread lines and the fact $|O|=1$". This is not accurate: the proof of Theorem 1.1 also invokes Theorem 1.4(b), i.e. the tangent lines $\ell(s,t)$, to separate $\mathcal L$ from $\mathcal L^\sigma$. Fix: say that the determination of $w$ uses only these lines; identifying $\mathcal L$ itself also needs Theorem 1.4(b).

**F5 (minor) — §7 "Parts of the system" versus `parts.py`/`relaxed.py`.**
- The paper says "The lines $\ell(s,t)$ and the spread lines alone".
- The code instead selects every line pattern tangent to exactly two quadrics (`kind=='T'`), not the transversals of the fixed pair $a,a'$.
- The pattern counts $(q+1)^2$ (16, 36, 64, …) suggest that the two families agree up to $C_0$, but the paper neither proves nor states this.
- Fix: describe the code's selection ("lines tangent to two quadrics of $\mathcal Q$"), and add a sentence (with proof, or noting the count) that these are, up to $C_0$, the lines $\ell(s,t)$.

**F6 (minor) — §7, middle parameters.** The paper says "runs of 50 minutes for each residue that has to be searched, with the $C_0$-invariant classes excluded". Per `NOTES.md` and REPRO §2, the $q=13$, $x=85$, $\rho=0$ run was a plain `census.py` enumeration with no exclusion; only $\rho=8$ used `excl.py`. Fix: state the two runs separately.

**F7 (minor) — §7, "for every character" (Lemmas 6.2/6.3 bullet).** `yspan.py` checks the bound (c) only for $m$ with $2m\not\equiv0\pmod{q+1}$. That restriction is correct, since the trivial character and $\eta_L$ are excluded, but "confirmed numerically for every character" overstates it. The identity (b) also uses a different formula when $2m\equiv0$. Fix: "for every character other than the trivial one and $\eta_L$".

**F8 (minor) — §9.2/REPRO/LAYER14, two-machine claim.** The paper says "every finite result claimed in §7 is reproduced … on both machines". The records do not show this for machine A:
- REPRO §2 states only "Machine A: see the summary below (`machine_a_compare.txt`)", and no summary follows.
- LAYER14 row 26 says "machine A pending".
- LAYER14 also contains the unfinished fragment "readings: q=3:16? — see NUMBERS.md".

Fix: include the machine-A comparison output (ALL_STAGES_PASS or the differences), or restrict the claim to machine B. Remove the stale LAYER14 text.

**F9 (minor) — records, order-5 subgroup of PG(3,8) at $x=25$.** The time limits are recorded inconsistently, and one record names a run that cannot exist:
- §7 and `NOTES.md` say 1500 s per residue.
- REPRO §5 says "1500 s per residue".
- `run_suite.sh` runs `census.py 2 3 117 3000 … xonly=25`, i.e. 3000 s *per residue*, since `limit` is per residue (errata note 6).
- Errata note 6 cites a log `sub5_q8_x25_rho5_excl.log`. `excl.py` asserts `q % 2 == 1`, so it cannot run for $q=8$, and $\rho=5$ is not an allowed residue (`NOTES.md` gives 3, 4).
- So "re-run to the same limits" (§9.5) is not established for this run.

Fix: correct the errata entry and REPRO §5, and either re-run at 1500 s per residue or state the limit actually used.

**F10 (minor) — STATEMENT_SHEET row (1).** The row cites "`structure_check.py` … (all point counts of the BD class congruent to ρ)". The docstring of `structure_check.py` lists check (3), but the code implements only (1) and (2). Fix: implement (3) or delete the claim.

**F11 (minor) — NUMBERS.md, yspan entry.** The entry reads "rank q+1 for the q ≤ 31 rows (9 entries: … — 13 q with (d) rank…)", which is self-contradictory. Thirteen values of $q$ carry (d) in `yspan.log`. Fix: delete "9 entries".

**F12 (minor) — front matter and pins.**
- "the text is pinned in `records/frozen_revision_r1.txt`", but LAYER13/14 state that the final text differs from r1 (the $\Phi$ renaming, the Iverson and representative sentences, review edits). The pin is therefore stale.
- "Final version, 2026-12-28" is a version token.
- Fix: pin the final text's hash and remove the version wording.

**F13 (minor) — Abstract versus the LAYER14 record.** LAYER14 states that "the abstract has no … section reference", but the abstract contains "(§10)". Fix: delete "(§10)" from the abstract.

**F14 (minor) — Acknowledgements.** The paragraph begins "…used to write the Lean proofs…", then explains that these belong to another project, and later says "Every formalised statement is checked by the Lean kernel". For a paper with no Lean content this is confusing. Fix: keep the canonical scope sentence ("No numbered result … has a Lean formalisation …") and drop the references to Lean proofs written for this work.

**F15 (informational) — References.** [Ro13] (Des. Codes Cryptogr. 68 (2013)) is paired with "arXiv:2006.16352". A June 2020 arXiv identifier for a 2013 paper is implausible. Fix: verify the identifier or drop it.

**F16 (informational) — SCOUT.md §0.5.** The text contains an editing artefact: "includes the author's two arXiv entries? no —". Fix: clean it up.

Checked, no issue:
- **Section 3:** Lemma 3.1 (sign; $q\equiv-1\pmod r$); Theorem 1.2 (a),(b) and the $C/C_0$ consequences; Lemma 3.2 (lift, centraliser, uniqueness, conjugacy); the q-lists (2, 4, 16, 256; 3, 5, 9, 11, 19, 25, 29).
- **Section 4:** the model, i.e. $\nu(F^*)=(F^*)^2$, $|C|$, $|C_0|$, σ, ray and direction counts, $e$ a non-square, eq. (3); Lemma 4.2 (κ≠0, $\gamma^2=-\kappa/\kappa^q$, choice of $b$); eq. (4).
- **Section 5:** the four-line count of Lemma 5.1; Lemma 5.2 (including the non-square argument); the count in Lemma 5.3; Lemma 5.4 via (P5) on the $(q+1)/2>(q-1)/2$ directions of $P_1$ and Radon inversion; eq. (5) and Theorem 1.4.
- **Section 6:** the parity in Lemma 6.1; Lemma 6.2, where I recomputed $A=2(q+1)q^2$, $T\le-2(q+1)+2q(q^2-1)$ and $(A-T)/2\ge(q+1)^2$, and checked that $f$ is not an $m$-th power; the factor ½ in Lemma 6.3; $w_*$ and both cases of Theorem 1.1.
- **Remark 8.4:** the exchange argument.
- **Modular equality:** the claimed exclusions for $x=51,68$ ($q=13$) and $x=15$ ($q=7$).
- **Code and logs:** `pgm.solve` versus eq. (1), the residue filter, the `k_0=max` normalisation and `quad`; `bd_check` (a)–(d); the `full.log` gap, correctly disclosed; the logs against all §7 numbers.
- **Independent check:** the real row-space formulation and exhaustive branching of `indep_bd.py`.
- **Numbering:** all labels, cross-references and equations (1)–(5) resolve; no duplicates.
- **Prior art (§10):** the "what is new" sentence lies within the gate's NONE-FOUND rows; the search scope and limits are honest.
- **Limits (§§9.6, 11):** they state plainly what is proved and what is not certified, including the unreviewed companion preprints.