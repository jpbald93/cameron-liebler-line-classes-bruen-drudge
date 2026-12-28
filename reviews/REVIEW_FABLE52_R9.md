**Verdict: minor revision** — I found no error in any numbered statement or proof after a line-by-line check; the remaining defects are in the verification record, some stale reconciliation records, one weakly justified sentence in §7, and scoping of the prior-art and q=7 claims.

**F1 (informational) — §§2–6, 8 (remit A).** Checked: all numbered statements and proofs, including the edge cases q=3, 5, 9, 25, odd squares, characteristic 3 and q=2 in Corollary 1.3(b); no issue. Specifically re-derived:
- Lemma 3.1: q·χ ≡ ρ−x and q ≡ −1 (mod r) give χ ≡ x−ρ, so χ is constant on Σ′.
- Theorem 1.2: K₀ acts semiregularly on points; S/K₀ is regular on Σ; the gcd(q²+1,q+1) consequences hold for both parities.
- Lemma 3.2: r is odd, r | q²+1, ord_r(q)=4, the lift of order r exists because r∤q−1, and λ^r=1 forces λ=1.
- Corollary 1.3: the q-lists are right (5, 17, 257, 65537 for q=2, 4, 16, 256; 5, 13, 41, 61, 181, 313, 421 for q=3, 5, 9, 11, 19, 25, 29; q=7, 13, 17, 23, 27, 31 fail).
- §4 and Lemmas 4.1–4.2: eq. (3); the polar form equals a_d(ν(v)Tr_{K/L}(ξ)); the point count q²+1; κ=βs+β^q t^q≠0; γ²=−κ/κ^q.
- Lemmas 5.1–5.4 and Theorem 1.4: the four-line cover sums to 2q; the norm sum on a line is −η(N(z)); the count (q−1)/2 in Lemma 5.3; the parity contradiction for O=∅; eq. (5) on all three kinds of line.
- Lemmas 6.1–6.3: the diagonal pairs give 2(q+1)(q²−1) to A and −2(q+1) to T; the off-diagonal pairs give +2(q+1) to A; (A−T)/2 ≥ (q+1)(q²+1−q²+q) = (q+1)²; the factor ½𝒮(z) is right.
- Theorem 1.1: w=w_*, the two cases, and distinctness of the 4(q+1) classes.
- Remark 8.1: the sign ϑ is correct and independent of the ray chosen on ⟨s⟩.
- Remark 8.4: n_P=(2q²+q−1)/2 coincides with one of the six listed values only at q=3.
- Problems 8.2–8.3: the residue sets {0,1,7,8} (q=13, x=85) and {4,5} (q=7, x=25) and ρ↦1−ρ are correct.

**F2 (minor) — (P3), §11, STATEMENT_SHEET row (2).** The passage "and Σ_P η(Φ(P))=0: at a point P∈Q exactly … hence Σ_P c(P)=(q²+1)/2: BD^ε(Q) is …" is a run-on. It also leans on "[Ih24, §5.1.1] |T⁺|=|T⁻|", which no record shows was checked in the survey. The transitivity used must be that of the isometry group, since similarities with non-square multiplier swap T^±; the text says only "O⁻(4,q)". §11 and the sheet still call this "one line". Fix: prove |T⁺|=|T⁻| internally (a similarity of Q with non-square multiplier, e.g. σ for Q_d, swaps them; or #{v:Φ(v)=c} is the same for all c≠0), split the sentence, and drop "in one line".

**F3 (minor) — §7, first bullet.** "the 2(q+1) rotations are pairwise distinct as S/C₀ acts regularly on the rays" does not follow: a regular action on coordinates does not make the rotations of a vector distinct. Rotation by q+1 (σ) even preserves the maximum set of a Bruen–Drudge vector. The claim is true, but for a different reason: the S-stabiliser of the class is exactly C₀ by Theorem 1.2, or σ swaps the two off-Q values. The q+2 count is the sole identification for 13≤q≤31, so state the correct reason.

**F4 (minor) — §9.2, `run_suite.sh`, `machine_*_compare.txt`.** The deposited driver is not the script that produced the machine outputs.
- Its prebuild list includes (2,3) and would print `tables 58`; both machine reports print `tables 56`, and the comparator accepts either. The q=8 tables were therefore built by concurrent jobs, which the prebuild exists to prevent.
- The order-17 stage was a loop "stopped after x=68", a manual intervention the driver cannot express. This one is disclosed; the 56/58 discrepancy is not.
- The paper says the driver "writes its completion marker after `wait`"; the deposited script writes `SUITE_DONE` only if no error token is found.

Fix: deposit the driver actually run (or re-run with the deposited one), make the comparator require one table count, and align the sentence with the script.

**F5 (minor) — §7, §9.2, Problem 8.2, §11.** "The first case not covered by Corollary 1.3(c), by [B25] or by the searches of §7 is q=13" rests on a single uncertified INFEASIBLE (2410 s, machine A only) for a command whose shipped run ended UNKNOWN. The encoding control never shows the solver recovering a freed witness (UNKNOWN in 30 s and in 45 s). [B25] is an unreviewed preprint. The hedges are present elsewhere but not in that sentence. Fix: repeat the run on machine B or with a second solver or proof logging, or write "the first case with no search result at all".

**F6 (minor) — §9.1 versus STATEMENT_SHEET, LAYER14, LAYER15, REVIEW_TRIAGE.** "Every numbered statement has a check record … with final-text reconciliation sections" is not true of r9.
- The sheet's section is headed "(r6)"; LAYER14 and LAYER15 audit "revisions r1–r4" and reconcile through r5–r6 only.
- The r7–r9 changes are not reconciled: (P3) rewritten three times, the torus sentence deleted, the Theorem 1.4 symmetry sentence, the Remark 8.4 opening.
- LAYER14 rows 3 and 12 still write ε for ω; row 22 says "four A" where the paper says B; the r5–r6 note names the Lemma 5.2 summation variable "u" (now λ).
- The triage still says the title block "pins … the r7 record" and cites `frozen_revision_r6.txt`.
- The r9 row of the triage is "(filled on dispatch)": the pinned text, including the corrected (P3), has no completed review in the record.

Fix: reconcile all three layer files and the sheet to r9, or qualify the §9.1 sentence.

**F7 (minor) — §9.1 versus LAYER14 coverage limits.** §9.1 says "[LN, Theorem 5.41] (checked as quoted)"; LAYER14 lists [LN] among sources "not re-read line by line for this paper". The quoted form of (P6) is the standard one, but the record does not support "checked". Fix: reconcile the two statements.

**F8 (minor) — STATEMENT_SHEET, LAYER14 row 18, §7.** Lemma 6.1 is credited to "`bd_check.py` (c)", which tests w=w_*, not the Y-sums; only `jlines.py` (4) tests Lemma 6.1. §7 calls the `structure_check.py` items "(i) and (ii)" while §9.5 and the docstring say (1)–(2). What that program tests (the norm criterion N_{K/F}(w−w^q) for tangency) is not a statement of the paper. Fix: correct the attributions and say what is tested.

**F9 (informational) — remit B, §7 against code and logs.** Checked: the model, the per-pattern equation, the Gavrilyuk–Metsch residues, the total-weight equation, k₀=max, `quad`, T/Y classification, `relaxed.py`, `yspan.py`, `bd_check.py` (a)–(d), `excl.py`, and every §7 number against the shipped logs and NUMBERS.md; no undisclosed discrepancy. Specific confirmations:
- q+2 for q≤31; 4(q+1) for q≤19; no modular filter q≤11; T-pattern counts (q+1)², q≤29; relaxed q≤9; 12579 at q=5.
- 30 odd prime powers ≤101 and 13 rank rows; 2(q+1) per case in `bd_check`; 839 s and 1062 s.
- 15 group-C entries plus the re-run q=3, 7, 9; 323 = 184+139 odd prime powers <2000.

Two notes. `pgm.solve` initialises the status to "INFEASIBLE", so a non-standard solver status prints INFEASIBLE; the §9.5 phrase "keeps the status of the previous residue" understates this (errata §14 says it correctly). "already force the same solutions" for T and relaxed is supported by counts and distributions only.

**F10 (informational) — §9.3.** The independent program covers prime q=3, 5, 7 only, prunes by floating-point LP, and never identifies a class as BD^±(Q); this is disclosed. "It shares the algebraic model … with the paper's proofs, which is what it is meant to check" is misleading: it checks the shipped enumeration, not the proofs. Fix: reword, and at these sizes build Sec(Q)∪T^ε(Q) from Φ_d directly and compare line sets.

**F11 (minor) — §10, GATE, SCOUT (remit E).** The counts 26/17/66/86/194/59/78/93/135/476, 33/0/1/3/0, 18, seven queries and `b7808c32` agree with SCOUT. The attribution of Theorem 1.2 is accurate: (a) is [Bcoll, 6.5], the odd-q consequence for C is Cor. 6.6, and (b) overlaps 6.2 only for prime order. Remaining points:
- The "what is new" sentence is not exactly the NONE-FOUND rows (it omits C6, C18, C19, C21); this is explained and acceptable.
- For a characterisation of the Bruen–Drudge classes, not reading [BD99] in full or Drudge's thesis, and not querying MathSciNet or zbMATH, is a material gap, though disclosed. Fix: close it before publication, or carry the limitation into the abstract.
- The "frozen" claim sheet was amended after the freeze (C17, C18, C2) and still prints C2 as `EXISTS-FULL` with ε/F notation. The concordance discloses this, but the remit's description of Theorem 1.2 as EXISTS-FULL is stale.
- GATE C1's locator lists only four of the seven topical counts.
- "Rodgers, arXiv:2006.16352": I could not confirm this identifier for a 2013 paper; an earlier round removed it from [Ro13] but it remains in §10. Verify it.
- NOTES.md dates the first session 27 Dec and the "second" 26 Dec, and gives two Mathlib commits (errata §2 covers only the commits).

**F12 (informational) — Abstract, Remark 6.4.** "in particular the group of order q²+1 stabilises none, for every q" does not follow "in particular" from a sentence about odd q; write "moreover". Remark 6.4's "uses only the lines ℓ(s,t), the integer translates k … and Σu=q" also uses (1) and χ∈{0,1} on those lines. The abstract is about 215 words with no citations; Remark 6.4's 16/32 and 36/48 agree with `yspan_exact_small.log`.

**F13 (informational) — remit D.** Checked: 20 numbered statements (Theorems 1.1, 1.2, 1.4; Corollary 1.3; Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3; Remarks 6.4, 8.1, 8.4; Problems 8.2–8.3), equations (1)–(5), §§1–11 and 9.1–9.6. No duplicate numbers, every cross-reference resolves, no stale numbering in the paper itself (stale labels survive only in the records, F6).

**F14 (informational) — remit F, presentation.**
- The canonical AI paragraph says the assistant "was used to write the Lean proofs" and "Every formalised statement is checked by the Lean kernel", in a paper with none; "checked each numbered statement against its informal counterpart" has no referent. The scope sentences mitigate; the house rule is noted.
- The supplement README says the proofs "have been read only by their (AI) author", against "the author's hand check" (errata §16 records this).
- §9.1 uses TeX quotes (``Final version, date.'') in Markdown.
- Symbol reuse: S (Singer cycle) / 𝒮(z) / S₀,S₁; T^± / T (sum in Lemma 6.2) / pattern T; a (spread line) / a_d / a₀; d (direction) / d (roots in (P6)); κ / κ₀; M (matrix) versus M (point count in code and records).
- References: all 19 are cited and every citation is listed; bibliographic data look correct. Spelling is British; no machine or model names in the paper.

**F15 (informational) — remits C and G.** Checked: 58/58 hashes, `QUICK CHECK: PASS` (exit-status caveat disclosed), both `ALL_STAGES_PASS` reports, heavy-run statuses, controls, the "not re-run" list, §9.6 and §11. Apart from F4–F7 nothing is overstated. The paper says plainly that the proofs are prose, the computations are finite uncertified confirmations, there is no Lean formalisation, the companion preprints are unreviewed, and no independent human has refereed it. Report arrival times of 11–40 s for one reviewer on this packet confirm the "limited depth" caveat.