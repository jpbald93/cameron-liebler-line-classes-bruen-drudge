**Verdict: minor revision** — I found no error in any numbered statement or proof of §§2–6 and §8, but the verification and prior-art records misquote the final text in several places, some verification claims are stronger than the records support, and a few proof and presentation points need tightening.

**F1 (informational) — (A) §§2–6, 8, mathematics.** Checked line by line: (P1)–(P6); Lemma 3.1 (the congruence χ ≡ x−ρ mod r, using q ≡ −1); Theorem 1.2 (a), (b) and the C/C₀ consequences; the torus T₂ (order (q+1)², contains K₀); Lemma 3.2; Corollary 1.3 including both q-lists and the case q=2; the model of §4 and eq. (3); Lemmas 4.1, 4.2; eq. (4); Lemmas 5.1–5.4; the proof of Theorem 1.4 and eq. (5); Lemma 6.1; Lemma 6.2 (A = 2(q+1)q², T ≤ −2(q+1)+2q(q+1)(q−1), ½(A−T) ≥ (q+1)²); Lemma 6.3; the proof of Theorem 1.1; the sign ϑ in Remark 8.1; the six point-count values and the q=3 coincidence in Remark 8.4. Edge cases q=3, q an odd square, characteristic 3 and q ≡ 1 mod 4 raise no problem. No statement is false as stated. The points below on proofs are gaps of exposition only.

**F2 (minor) — (P3).** "the points off Q split equally between η(Φ)=1 and −1" is asserted without proof, yet the parameter (q²+1)/2 of BD^ε(Q) rests on it; §11 also says the Bruen–Drudge construction is "cited, not reproved" while (P3) now gives a proof. Fix: add one line (in the model, σ fixes Q_d and reverses η∘Φ_d, and all elliptic quadrics are projectively equivalent; or cite the standard count), and reword §11 and the gate consequence "the paper proves none of them".

**F3 (minor) — Proof of Theorem 1.1, distinctness.** "so Q′ is the zero set of c−c∘σ … (Theorem 1.4(a))" cites the theorem whose converse is being established. It needs only the direct computation c−c∘σ = (ε/q)η∘Φ for c = ½1_Q + (ε/2q)η∘Φ, and the same for the complement, whose weight is 1/(q+1) − c. Fix: replace the citation by that computation.

**F4 (minor) — Proof of Lemma 5.2, notation.** "Σ_t η(t²−D)" and "(t−y)(t+y)=D" reuse t, which in the same lemma is the fixed element of L with [t] ∈ S₁. Fix: rename the summation variable.

**F5 (minor) — (F) notation.** a₀ (the element with a₀²=η₀) and a_o (the linear form of the direction o) are almost indistinguishable in print and appear together in Lemma 4.2(ii) and §5. Other clashes remain: S / S₀, S₁ / 𝒮(z); T₂ / T^± / T (Lemma 6.2) / pattern type T; N = N_{L/F} / N in (P6); κ / κ₀; Y(s,t) / pattern type Y; "(1) and (2)" for program items next to equations (1), (2) in §7. Fix: at least rename a₀ (or the forms a_d) and write "items (i), (ii)" for program items.

**F6 (informational) — Lemma 3.2 and Singer-cycle facts.** "all Singer cycles are conjugate" and the centraliser statement are standard but uncited, and the gate records Lemma 3.2 as `NONE-FOUND`. Fix: cite a textbook source and record the row as standard rather than not found.

**F7 (minor) — (D)/(E) records misquote the final text.** `LAYER15_CLAIMS.md` (row 2 and its reconciliation), `LAYER14.md` (reconciliation row 7) and `SCOUT.md` §2 quote the paper as saying "Theorem 1.2 is only partly new …". That phrase is not in the text under review; §1 now reads "Part (a) of Theorem 1.2 is an application of …", a change `REVIEW_TRIAGE.md` records under round 4, Astra F40. The claim table therefore certifies wording that no longer exists. Fix: re-quote the final text.

**F8 (minor) — (D) `STATEMENT_SHEET.md` stale rows.**
- Row (3) still has "ν(l + εl′)", although its reconciliation says "equation (3) and Lemmas 4.1–4.2 use ω".
- Row Remark 8.4 says "a complement at q=3"; the paper says the case q=3 "is not asserted here".
- Row (2) says "cited [BD99]" although (P3) now proves the class property.
- Row Lemma 5.2 gives the older, weaker last clause.

Fix: correct the four rows.

**F9 (minor) — (D) `LAYER13_BLIND.md`.** It says "the mathematical content of all statements is unchanged" while listing, in the same paragraph, that Lemma 5.2 "was strengthened" and Remark 8.4 gained the "odd-q>3 restriction". By the triage, the Remark 8.4 change corrected a wrong count and a statement false at q=3. Fix: say that these statements changed after the blind restatement and were not restated.

**F10 (minor) — (E) the "frozen" gate was edited after freezing.** `GATE.md` says the claim sheet was "frozen at 02:50Z (before any edit of the paper text…)" and that "the frozen wording of the verdict column is kept as signed". But:
- claim C18 carries the round-2 wording "rank q−1 modulo the primes tried" (triage R2, Astra F11: "gate C18 'fail' … applied");
- claim C17 cites `REPRO.md`, which did not exist at the freeze (admitted in the concordance);
- the signed Decision paragraph contains "(reassessed `EXISTS-PARTIAL` in the concordance below)".

§10's "was frozen before the text was edited" is therefore not accurate for the sheet as deposited. Fix: deposit the 02:50Z sheet unaltered (hash it) with all later changes in the concordance only, or say plainly that the sheet was amended.

**F11 (informational) — (E) scope of §10 against the gate.**
- The "what is claimed" sentence is not the full `NONE-FOUND` set: it omits C6, C18, C19, C21. This is explained and acceptable.
- §10 lists as `EXISTS-FULL` "the d=4 congruence of [Bcoll, Theorem 6.2] and the involution statement [Bcoll, Corollary 6.6]", which are not rows of the gate. The signed `EXISTS-FULL` rows are C2, C5, C20, C22. Fix: describe the rows as signed and then the concordance.
- The reassessment of Theorem 1.2 to `EXISTS-PARTIAL` is mathematically right. [Bcoll, Theorem 6.2] as quoted gives only r | x for a prime r, whereas (b) gives |H| | x (for example 25 | x at q=7). One sentence saying this would justify the reassessment.
- The attribution of part (a) to [Bcoll, Theorem 6.5] and of the odd-q consequence to Corollary 6.6 is accurate as far as the quoted statements in `SCOUT.md` allow. The text of [Bcoll] was not supplied to me.

**F12 (minor) — (E) coverage.**
- §9.1 says the Bruen–Drudge construction is taken "from the abstract of [BD99] and the survey". `SCOUT.md` §2 records only the survey description, and `notes/NOTES.md` says "OpenAlex has no abstract". Fix: record where the abstract was read, or drop "the abstract".
- A paper that characterises the Bruen–Drudge classes has not read [BD99], [Dr98], or MathSciNet/zbMATH. This is disclosed, but it is the main residual novelty risk and should be closed before any stronger wording.
- [BP08] treats subgroups with primitive-prime-divisor elements in the Cameron–Liebler setting and is cited only "for the original question". Fix: state explicitly how Corollary 1.3 relates to it.

**F13 (minor) — (C) §9.1, weight of the automated review.** The triage table shows Argon's reports arriving 42 s, 11 s, 22 s and 31 s after dispatch (r1–r4). The triage nevertheless states "All four confirmed the proofs of §§3–6 line by line". The same record shows the "line-by-line" rounds passing a false sentence in the proof of Lemma 5.2 until round 4, and a wrong count in Remark 8.4 introduced in r2. §9.1's "reviewed independently by four model families … with the same full remit" should not be read as four full checks. Fix: report turnaround times in §9.1, or count three substantive reviewers. Also remove the model name "(Argon)" from the paper text.

**F14 (minor) — title block, "Final version".** The text is labelled "Final version, 2026-12-28" and pinned as r5, but the triage row for r5 reads "(filled on dispatch)". The final text has therefore not been through the review that §9.1 describes; r4 was the last revision reviewed. The remit's house rule also says "no version token", while the triage declines this on the ground that the format checker requires the line. Fix: resolve the rule conflict explicitly, and state in §9.1 which revision was last reviewed and what changed after it.

**F15 (minor) — (C) §9.2, driver versus what was run.** §9.2 says the computations were "re-run … with the commands … recorded in `REPRO.md` §2" and describes `run_suite.sh` as the driver. `REPRO.md` §2 admits the order-17 stage on the machines "used the equivalent loop `census.py 13 1 140 2000 symm`, stopped after x=68", that is, a manually stopped process and not the deposited `xonly` commands. The deposited script is thus not the script that produced those logs. Fix: say so in §9.2, or re-run that stage with the deposited commands.

**F16 (minor) — (C) §9.2, comparator wording.**
- "the comparator's clean-status check (no error token in any log)": `compare_logs.py` inspects only the stage files it opens (not `00_gcc.log`, `12_spanning_gcc.log`, or the per-q files as such). The driver's own grep omits the token `Error`.
- "the reproduced logs add … the separately run excluded-only cases x=5,15,30 of the order-5 subgroup of PG(3,8)": these lines are already in the shipped `sub5_q8.log`; only duplicate headers are added.
- The required status `INFEASIBLE` for `13_sub5_q7_x25_rho5_excl.log` is hard-coded after the fact and differs from the shipped `UNKNOWN`; this is disclosed.

Fix: correct the two sentences.

**F17 (minor) — (C) software versions.** No record gives the OR-tools, Python, numpy or scipy versions on any machine. The q=7, x=25, ρ=5 conclusion rests on one uncertified CP-SAT `INFEASIBLE` (2410 s, machine A only) where the shipped run of the same command ended `UNKNOWN`. Without the solver version it is not reproducible in the strict sense. Fix: record versions; repeat the run on machine B or with a second solver. The timings are at least consistent: machine A is about 1.3× faster than the shipped machine on q=29 (650 s against 839 s), so 2410 s there is beyond the shipped 3000 s limit.

**F18 (informational) — (C) "three machines".** §9.2 has checksums on "the local machine and on two further machines"; `REPRO.md` calls machine A "the Linux host" and errata §5 calls the local machine "(Linux)". Fix: state whether local and machine A are distinct. The record also names operating systems; the paper does not.

**F19 (informational) — (C) §9.3 and §9.4.**
- `indep_bd.py` does what §9.3 says: own field, own lines, kernel criterion, LP branching, exact check of accepted vectors, prime q only. Its logs match the paper: 18/26/34 solutions, 26/62/114 line orbits, and the n_P distributions of `enum_all.log`.
- It does not test the ray model ν, and its pruning is uncertified; both points are stated.
- `negctl.log` supports §9.4 as worded.
- `yspan_exact_small.py`, cited in Remark 6.4, was not among the supplied sources; only its log was. I could not check it.
- Typo in §9.4: "§9.2. the controls are recorded".

**F20 (minor) — (B) §7 against the code and logs.** All numerical sentences of §7 agree with the shipped logs and `NUMBERS.md`:
- q+2 normalised solutions for the 13 odd prime powers q ≤ 31; 4(q+1) for q ≤ 19; no modular filter for q ≤ 11.
- Parts T for q ≤ 29, with (q+1)² T-patterns; relaxed for q ≤ 9; 12579 at q=5.
- `yspan.py`: 30 odd prime powers q ≤ 101, rank for the 13 with q ≤ 31; `bd_check.py`: 2(q+1) for each case.
- 839 s and 1062 s ≈ 14 and 18 minutes.
- All modular exclusions and allowed residues recomputed (q=7: x=15, 20 excluded, x=25 → {4,5}; q=13: x=51, 68 excluded, x=85 → {0,1,7,8}; q=8: x=5, 15, 30 excluded).
- "odd q ≤ 49" for the group C holds only with the re-run of q=3, 7, 9; this is disclosed.

Omissions and wording:
- The model bounds 0 ≤ k_i ≤ ⌊(q²+q+1−ρ)/(q+1)⌋ are stated only for `parts.py`. The `pgm.py` docstring says "0 <= k_i <= q".
- `solve` stops at `maxsol=5000` solutions; this is harmless here but unstated.
- The supplement README says `full.log` was "written by an earlier version of the solver". Neither §7 nor the errata says so.
- "looping over every second point e≠⟨1⟩" reads as "every other point". Write "every point e≠⟨1⟩, taken as the second point of the line". The program's own output "36 non-spread lines through a point" is an iteration count; say so in the errata.

**F21 (informational) — (B) code checks with no finding.** The following agree with their description:
- `pgm.model` (q+1 base lines), `rows_for`, and the total-weight equation.
- `gm_ok` (C(x,2)+n(n−x) ≡ 0 mod q+1).
- The `symm` normalisation, valid because the Singer cycle permutes the residues mod N cyclically.
- The `quad` identity Σc² = x(q²+q+1−x)/(q²+q).
- `excl.py`, which excludes all 16 (or 28) unnormalised C₀-classes, hence all rotations.
- `relaxed.py`.
- `jlines.py` (4), whose number of direction sets equals the number of Y patterns: 6, 14, 26, 42, 62.
- `yspan.py` (b), including the η_L correction −(q+1)².
- The counting argument "two rotations … and q … giving the q+2", which matches the logged distributions.

**F22 (informational) — (D) inventories.**
- Numbered results: Theorems 1.1, 1.2, Corollary 1.3, Theorem 1.4, Lemmas 3.1, 3.2, 4.1, 4.2, 5.1–5.4, 6.1–6.3, Remarks 6.4, 8.1, 8.4, Problems 8.2, 8.3 — 20 items, no duplicate number, none stale.
- Equations (1)–(5) are each defined once and every reference resolves.
- Sections 1–11 and 9.1–9.6: every "§" reference resolves.
- (P1)–(P6) are all used.
- Every citation key has a reference entry and every reference is cited.
- Apart from F7–F9, the sheet, §9 and the paper agree.

**F23 (informational) — (D) dates in the author's notes.** `notes/NOTES.md` dates the first session 27 December and the second 26 December ("user's local date"), and gives two Mathlib commits for 26 December (errata §2 covers only the latter). The search record of §10 does not depend on these, but `SCOUT.md` quotes them. Fix: one sentence in the errata on the session dating.

**F24 (informational) — (F) abstract, references, spelling, AI paragraph.**
- The abstract has about 200 words, no citation and no section reference, and agrees with the body.
- British spelling is consistent in the paper (search-query strings apart).
- No host names appear in the paper.
- The canonical AI paragraph says "was used to write the Lean proofs" and "Every formalised statement is checked by the Lean kernel" in a paper with no Lean. The scope sentences neutralise this, but the paragraph still reads oddly.
- The supplement README's "read only by their (AI) author" conflicts with "checked each numbered statement … by hand"; errata §16 is the only reconciliation. A reader of the deposit should be pointed to it from §11.

**F25 (informational) — (G) limits.** §11 and §9.5–9.6 state plainly:
- the proofs are prose with no Lean formalisation;
- the computations are finite confirmations with uncertified CP-SAT;
- the independent check covers q=3, 5, 7 and shares the model;
- the cases q=13, x=85 and q=8, x=20, 25 are unsettled;
- [Bcoll] and [B25] are unreviewed preprints;
- no human referee has read the paper.

No overstatement was found beyond F13–F17.

**F26 (informational) — (H) Problem 8.2 and [B25].** The paper calls [B25, Theorem 1.1] "a separate classification statement", while the gate (C19) and the `LAYER14.md` reconciliation say it "settles" q=7, x=25. If [B25] is accepted, an order-5 collineation is a non-trivial stabiliser and the q=7 case reduces to deciding which of the six listed classes admit an element of order 5. One sentence making this explicit would remove the dependence on the uncertified run. Fix: add it, or align the records with the paper's weaker wording.