**Verdict: minor revision** — the proofs of Theorems 1.1, 1.2 and 1.4, Corollary 1.3 and all lemmas of §§3–6 check line by line with no error, but Remark 8.4 contains a false numerical statement, and the verification records are in places stale against, or overstated relative to, the printed text.

**F1 (major) — Remark 8.4.** "at the other $q^2$ points of $Q$ the number $n_P$ stays $q^2+(q+1)/2$" is false. The change in $n_P$ is (lines of $\pi$ through $P$) − (lines through $P$ and $R$). For $P\in Q\setminus\{R\}$ we have $P\notin\pi$, so the secant $PR$ is removed and nothing is added: $n_P=q^2+(q-1)/2$. The printed values also contradict (P2), since $(q+1)/2\not\equiv q^2+(q+1)/2 \pmod{q+1}$; the corrected value is congruent to $n_R=(q+1)/2$. Example $q=3$: $n_R=2$, other points of $Q$ have $10$, not $11$. LAYER14 row 25 does not check this sentence, and LAYER13 marks the remark "identical". Fix: replace by "$n_P=q^2+(q-1)/2$" (and, if wanted, $n_P$ rises by $q$ on $\pi\setminus\{R\}$); re-audit the remark.

**F2 (minor) — §7 / §9.2 / §11 / NUMBERS.md, the $q=7$, $x=25$ exclusion run.** Three statements disagree. §7 says the middle parameters "were not settled either" and then reports INFEASIBLE in parentheses. §9.2 says the run "settles that case: every class invariant under the subgroup of order 5 is $C_0$-invariant". §11 says "the middle parameters are not settled". NUMBERS.md lists the run only as "UNKNOWN 3000 s" in its §7 block. The INFEASIBLE verdict is one uncertified CP-SAT run on one machine, where the shipped run was UNKNOWN. "Every class" also needs the $\rho=4$ case (by complementation $\rho\mapsto1-\rho$, stated only in NOTES.md) and the uncertified $x=5,10$ runs. Fix: say once, consistently, "INFEASIBLE in one uncertified run on machine A, consistent with [B25]"; state the complementation argument; do not write "settles".

**F3 (minor) — §9.4, the exclusion control.** The `droplast` control shows only that the dropped class is a feasible point of the model; the solver itself returned UNKNOWN in 45 s. It therefore does not test the solver's ability to find a non-excluded class, which is what the INFEASIBLE verdict of F2 rests on. "(one of the $16$ known classes with $k_0=\max$)" also reads as if 16 classes have $k_0=\max$; for $\rho=5$ only 2 of the 16 do. `negctl.py` was not supplied for this review, so only its log could be checked. Fix: run `droplast` to completion (expected FEASIBLE with the dropped class) and reword.

**F4 (minor) — LAYER14.md against the printed text.** Three points.
- Row 17 (Lemma 5.4) audits a different proof: "$O=\emptyset\Rightarrow u^-=0\Rightarrow C$ stabilises $\mathcal L\Rightarrow x\in\{0,q^2+1\}$". The printed proof ends with "$u^-(z)=k(z)-k(\eta_0z)$ is odd and nonzero". Both arguments are valid, but the audit is not of the printed text.
- The list "Changes from the author's manuscript (all recorded, none silent)" omits edits that LAYER13 records as made: Lemma 5.4, the symmetric sentence of Lemma 4.1, the $\chi(t,s)$ convention, the multiplicity sentence of Lemma 6.2, the recovery sentence in Theorem 1.1, and the rewording of Remarks 6.4, 8.1 and 8.4.
- Row 22 quotes "exactly four A seem to fail", which is no longer the printed wording.

Fix: re-audit rows 17, 22 and 25 on the final text and complete the change list.

**F5 (minor) — §9.1, "with final-text reconciliation sections"; title block.** Only LAYER13 has a real reconciliation. LAYER14 and LAYER15 end with conditional stubs ("If the review rounds change … when present"), and STATEMENT_SHEET.md has none. REVIEW_TRIAGE.md, cited for layer 12, is not in the supplied records. The title says "Final version" but the text is "pinned in `records/frozen_revision_r1.txt`", while LAYER13 describes round-1 edits relative to r1 and §9.1 speaks of "frozen revisions" in the plural. It is unclear whether the printed text is r1. Fix: pin the hash of the final text, write the reconciliations, or delete the claim.

**F6 (minor) — LAYER15_CLAIMS.md row 1.** It quotes §1 as "What is new in this paper is Theorem 1.1…" and §10 as "the statements of Theorems 1.1 and 1.4 were not found in the sources checked, which is not a claim that they are new". Neither sentence is in the paper; the current wording is quoted correctly further down the same file. Row 15 lists eight counts and omits 194 and 476. Fix: update the rows.

**F7 (minor) — §9.2 / REPRO.md §2 against `compare_logs.py`.** Three overstatements.
- "admits only whitelisted differences" / "extras fail unless whitelisted": for 13 of the 20 stages `allow_extra` is `lambda m: True`, so every extra line is accepted. Only missing shipped lines are checked there.
- REPRO: "the heavy/xonly logs must exist on machine A". The script prints "not run on this machine" for any missing `13_*` file on any machine and still passes.
- §9.2: "Every computation claimed in §7 was then re-run … on both machines". The four time-limited runs were on machine A only, as §9.5 says.

Fix: describe the comparison as "every shipped line reappears; extras unchecked for the concatenated stages"; add a machine flag for the heavy logs; qualify the sentence.

**F8 (minor) — Remark 8.1.** The sentence "The programs and logs are kept in the supplement (`superseded/`); … is open." is printed twice. The phrase "hence 'seem to fail'" refers to wording that no longer occurs in the remark. STATEMENT_SHEET still says "four A fail", although the remark itself says a deficiency modulo the primes tried is "indicative only". Fix: delete the duplicate and the dangling quotation; align the sheet.

**F9 (minor) — Theorem 1.2 header and §10 (attribution).** The header attributes the whole theorem to "[Bcoll, Theorems 6.2 and 6.5, Corollary 6.6]". By the paper's own account, part (b) for arbitrary $H$ is not in [Bcoll], and Theorem 6.2 is used in no proof here. The gate's verdict table, its "Decision" paragraph ("Four rows are EXISTS-FULL … C2") and SCOUT §1/§5 still say EXISTS-FULL for C2; only the concordance says PARTIAL. §10 omits Lemma 3.2 (C6, NONE-FOUND) from its verdict lists. Fix: header "(part (a): [Bcoll, Theorem 6.5]; cf. Theorem 6.2, Corollary 6.6)"; add a superseding note in SCOUT; state C6's verdict in §10.

**F10 (minor) — (P3) and the dependence on [BD99].** That $\mathrm{BD}^{\pm}(Q)$ is a Cameron–Liebler class is taken from [BD99], whose full text was not read (§9.5), and Theorem 1.1's "exactly the $4(q+1)$ classes" rests on it. The paper's own identity (2) gives it in one line: with $c=\tfrac12\mathbf 1_Q+\tfrac{\varepsilon}{2q}\eta\circ\Phi$, $M^\top c=\chi_{\mathrm{Sec}}+\chi_{T^{\varepsilon}}$. Fix: add this line to (P3).

**F11 (minor) — small proof omissions (statements true).**
- Lemma 4.1: "two on each of the rays $[s+\mu t]$" needs these rays pairwise distinct and distinct from $[s],[t]$. This follows from $s,t$ being $F$-independent and should be said.
- Lemma 4.1 uses that $Q_d$ is an elliptic quadric with $q+1$ tangents at a point; the justification ("$q^2+1$ points, so elliptic") appears only in the proof of Theorem 1.4. Move it to §4.
- Corollary 1.3(b),(c): passing from "$|G|$ divisible by the prime" to an element of that order needs Cauchy's theorem (noted in LAYER14, not in the proof).
- Lemma 6.3: "$\sum_{d\in Y(1,z)}\psi(d)=\tfrac12\mathcal S(z)$" needs $\gamma^{-1}+\gamma z\ne0$ for non-square $z$ (true, since $-\gamma^{-2}$ is a square) and exactly two $\gamma$ per direction.
- Theorem 1.1, distinctness: "$Q$ is recovered as the quadric with $\mathrm{Tan}(Q)=\mathcal L\triangle\mathcal L^\sigma$" should state that $\sigma$ fixes $Q'$ and exchanges $T^{\pm}(Q')$.
- §1: $a,a'$ are used in the $T_2$ sentence before they are defined.

**F12 (minor) — notation.**
- $a_0$ (element of $L$ with $a_0^2=\eta_0$) and $a_o$ (linear form with kernel $o$) are nearly indistinguishable and occur in adjacent arguments.
- $\nu$ is $\mathrm N_{K/L}$ and also a summation variable in (P5).
- $M$ is the incidence matrix, but in §7 "$\rho M$" means the number of points; the equation "… $=(q+1)(q^2+q+1)x-\rho M$ divided by $q+1$" should be displayed as a fraction.
- $\theta$ is a character in (P6) and Lemma 6.2 and a sign function in Remark 8.1.
- $\epsilon\in K$ against the signs $\varepsilon,\varepsilon_o$.
- The constants $c_0,c_3$ sit beside the weights $c$ and the group $C_0$, and there is no $c_1,c_2$.
- $k_0$ in "$k_0=\max$" (§7) is undefined in the paper.

Fix: rename ($a_0\to\alpha_0$, say) and define.

**F13 (minor) — §7, description of the identity tests.** "were tested in the model … with random integer functions $u$" omits that `identities.py` and `jlines.py` test 60, respectively 40, randomly drawn pairs $(l,l')$ per $q$, not all pairs. For Lemma 5.2 only the first identity (T2) is tested, not the second identity or the non-square statement. `yspan.py` (d) uses only the first $q+1$ non-square $z$, with rotations. Fix: say "on a random sample of 60 (40) pairs" and name what is tested.

**F14 (minor) — STATEMENT_SHEET.md.**
- Row (1) lists `structure_check.py` (1)–(2) as a check of the residue equation; those items test tangency counts, not eq. (1). No program checks (1).
- Row (4) cites `identities.py` (T2), while LAYER14 row 4 cites (M).
- The apparatus cites `namecheck.py`, which was not supplied.

Fix: correct the rows.

**F15 (informational) — §7, group $C$.** The sentence "no solution for odd $q\le49$" is true only with the re-run (shipped `full.log` has 15 entries; $q=3,7,9$ added), which the paper and errata disclose. README adds that `full.log` was "written by an earlier version of the solver"; this is not in the errata, though it is harmless because the re-run reproduces every line.

**F16 (informational) — Acknowledgements against README.** The paper says the author "checked each numbered statement … by hand". The pinned README says the proofs "have been read only by their (AI) author" and "has not been checked by an expert". Record the discrepancy in SUPPLEMENT_ERRATA.md. In the canonical paragraph, "against its informal counterpart" and "Every formalised statement is checked by the Lean kernel" are vacuous here; the scope sentence covers this.

**F17 (informational) — GATE.md timing.** `claims_frozen_at` equals `prior_art_started_at` (02:50Z), yet claim-sheet row C17 (the frozen sheet, not only a locator cell) already cites `REPRO.md`. The concordance covers the locator cells only. LAYER13 dates a "house text" at 03:13Z, which fits "before any edit" only if no house text existed at 03:10Z. Clarify. SCOUT gives [B25] as record 25580394; the reference list has DOI …25580393.

**F18 (informational) — NUMBERS.md.** "x=5,10 INFEASIBLE (star 0 s, 10 s)" is garbled. "q=8, x=25: UNFINISHED 3000 s" is listed under the `excl.py` exclusions but is a `census.py` run. "$2(q+1)$ pairs per (P5)" belongs to Lemma 6.2.

**F19 (informational) — abstract and §7, "confirmed by an exhaustive computer enumeration for $q\le31$".** For $13\le q\le31$ the logs give only counts and $n_P$ distributions. The identification is nonetheless rigorous, because the known $4(q+1)$ classes already account for $q+2$ normalised solutions; say so in one sentence. The caveats (no certificates; unnormalised only to $q\le19$) are stated in §11.

**F20 (informational) — Problem 8.2.** "The first case not covered by Corollary 1.3(c) or by [B25] is $q=13$": for $q=7$, order 5, the parameters $x=5,10$ are excluded only by the uncertified §7 runs ($x=15,20$ by [GM14]). Add "and the searches of §7".

**Checked, no issue.**

- **(A)**
  - Lemma 3.1: sign and $q\equiv-1 \pmod r$.
  - Theorem 1.2(a),(b) and the $C/C_0$ consequences, including the $T_2$ remark.
  - Lemma 3.2: $r$ odd, $r\mid q^2+1$, lift of order $r$, $\lambda^r=1\Rightarrow\lambda=1$, centraliser, uniqueness, conjugacy.
  - Corollary 1.3(a)–(c): the lists $2,4,16,256$ and $3,5,9,11,19,25,29$ re-derived ($q=31$: $481=13\cdot37$); the $q=2$ case of (b).
  - §4 model: orders of $C$, $C_0$, $\nu(a_0)=\eta_0$, rays and directions, eq. (3), the bijections to $S_0$, $S_1$.
  - Lemma 4.2(i)–(iii): $\kappa\ne0$, $\gamma^2=-\kappa/\kappa^q$, the choice of $b$.
  - Eq. (4); Lemma 5.1 (four-line count gives $2q$); Lemma 5.2; Lemma 5.3 (count $(q-1)/2$); Lemma 5.4, both cases.
  - Theorem 1.4: all line sums of $h$, (a), (b), uniqueness.
  - Lemma 6.1.
  - Lemma 6.2: $A=2(q+1)q^2$; the $(q+1)(q-1)$ off-diagonal pairs each bounded by $2q$; $(A-T)/2\ge(q+1)^2$.
  - Lemma 6.3; Theorem 1.1 ($w_*$ sums, both cases, complement signs); Remark 6.4.
  - Remark 8.1 identity (count of 323 odd prime powers below 2000 confirmed); Problem 8.3.
  - No special behaviour at $q=3,5,9,25$, odd squares or characteristic 3.
- **(B)**
  - Model, per-pattern equation, residues and the [GM14] filter, total-weight equation, $k_0=\max$, `quad`, the T/Y classification (T counts equal $(q+1)^2$), `relaxed.py`, `excl.py`.
  - `yspan.py` (correction term for $2m\equiv0$) and `bd_check.py` match the prose.
  - All §7 counts, ranges and times match the shipped logs and NUMBERS.md, apart from the items above.
- **(C)**
  - 58/59/66 file counts; `run_check.sh` (seven steps, exit status).
  - Timings.
  - The description of `indep_bd.py` (prime $q$ only, last irreducible polynomial, LP branching, exact check of accepted solutions, $4(q+1)+2$ solutions, pattern and orbit counts) matches the code and the $q=3,7$ logs; the $q=5$ log was not supplied.
  - §9.6 is accurate.
- **(D)**
  - Twenty numbered statements, no duplicate number.
  - Equations (1)–(5), sections 1–11 and 9.1–9.6: every cross-reference resolves.
  - No stale label in the paper itself (stale labels in the `bd_check.py` docstring are in the errata).
- **(E)**
  - Search counts and dates in §10 agree with SCOUT.md; coverage limits are stated.
  - The "what is claimed" sentence is a proper subset of the gate's NONE-FOUND rows (it omits C6, C18, C19, C21), which is acceptable.
- **(F)**
  - Abstract about 210 words, no citation or section reference, consistent with the body.
  - Every reference is cited and every citation listed.
  - British spelling throughout; no host names.
- **(G)** §11 and §9.5 state the limits plainly, subject to F2.
- **(H)** Nothing further.