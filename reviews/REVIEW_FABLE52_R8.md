**Verdict: minor revision** — I found no error in any numbered statement or in the proofs of §§3–6, but the (P3) justification added in the last revision is wrong as written, and several verification records lag behind or overstate against the final text.

**F1 (minor, must fix) — §2 (P3), parenthetical.** "in coordinates Φ=x_0x_1−ax_2²−bx_3² with P=⟨(1,0,0,0)⟩ and a,b squares, the tangents through P form a conic and the sign is the quadratic character of a nondegenerate binary form, taking each value (q−1)/2 times" contains three errors.
- With a, b squares the form −ax_2²−bx_3² is anisotropic only when −1 is a non-square. For q≡1 (mod 4) the displayed quadric is hyperbolic. The correct condition is that −b/a is a non-square.
- The tangents at P are the pencil of q+1 lines through P in the tangent plane, not a conic.
- An anisotropic binary form takes each sign at (q+1)/2 of the q+1 points. The value (q−1)/2 is the split case of (P5) and contradicts the "(q+1)/2 … and (q+1)/2" asserted in the same sentence.

The conclusion (equal split, N_+=N_-=q(q²+1)/2, Σc=(q²+1)/2) is true. It is used only for the parameter of BD^ε(Q), not in the proofs of Theorems 1.1 or 1.4. Fix: "Φ restricted to the tangent plane at P has radical P and induces an anisotropic binary form on the q+1 tangents through P, which takes square and non-square values (q+1)/2 times each." Alternatively drop the argument and read x off |Sec(Q)|+|T^ε(Q)|.

**F2 (minor) — §9.1, title block, LAYER14, STATEMENT_SHEET, LAYER13.** The paper says every statement has a check record "with final-text reconciliation sections" and the title says "restatement audit and claim table" are applied. The records stop short of the pinned text:
- LAYER14's reconciliation is "for r5–r6" and STATEMENT_SHEET's is "(r6)"; the text is pinned at r8.
- LAYER14 still describes (P3) as justified "by the tangent count" and Lemma 5.2 with "sum variable u" (the text now uses y and z).
- LAYER14 row 28 and GATE C22 say (P1)–(P6) are "cited, not proved" / "the paper proves none of them", yet (P3) now carries a proof.
- LAYER14 row 3 still writes ε for ω.
- The r8 rewrite of (P3) — the sentence in F1 — has no audit entry.

Fix: re-audit the r7–r8 changes ((P3), the Lemma 3.2 clause, the Lemma 4.1 independence sentence, the Lemma 5.2 proof) and relabel the reconciliations, or state in §9.1 that the audits cover the text up to r6 only.

**F3 (minor) — §9.2, REPRO §2, `run_suite.sh`, compare reports.** REPRO says "The commands and limits below are those actually run". The deposited prebuild list has 31 (p,k) entries, which gives 58 distinct tables, but both machine reports print "field tables: tables 56". The comparator accepts "tables 56" or "tables 58". So the machines ran an earlier driver (without the q=8 entry), not the deposited one. This comes on top of the already-disclosed order-17 loop difference. Fix: say that the deposited `run_suite.sh` is a later edit of the script that produced the machine outputs and list the differences, or re-run with the deposited script.

**F4 (minor) — §9.2, `compare_logs.py`.** "the comparator's clean-status check (no error token in any log) … certify the logs" is stronger than the code and contradicts the same paragraph ("the per-q files … are not opened by the comparator").
- The token scan runs only on the STAGES files and the xonly/heavy logs.
- `10_fullC.log` (the group-C stage, including the added q=3,7,9 blocks) and `12_spanning.log` are never scanned.
- The comparator does not check for `SUITE_DONE`.

Fix: "no error token in the stage logs it opens", or add the scan for the two files.

**F5 (minor) — Abstract.** "by earlier results on collineations … it is the largest subgroup of S …; in particular the group of order q²+1 stabilises none, for every q." For even q this needs Theorem 1.2(b), which is proved here; §1 and §10 say so, and [Bcoll, Theorem 6.2] gives only r | x for primes r. Fix: "by earlier results and an elementary orbit argument".

**F6 (minor) — Lemma 5.2, proof.** The line is "v+Fz" and the next clause counts "solutions of y²−D=z²", so z is both the direction vector and a dummy variable (the result of the last rename). Use another letter.

**F7 (minor) — title block, REVIEW_TRIAGE.**
- "sha256 `877c25d1`" is an 8-digit prefix; say "sha256 prefix".
- The round-7 triage note says the title pins "the r7 record", while the title names `frozen_revision_r8.txt`.
- The r8 triage row is "(filled on dispatch)", so the text labelled "Final version" has no completed review round on record.
- The "Final version" line and the r8 pin are version tokens. The remit's house rule says none; §9.1 says the format checker requires them. Resolve which rule holds.

**F8 (minor) — GATE.md, §10.** The sheet is headed "frozen at claims_frozen_at" (02:50Z), but the concordance says the C18 wording, the C17 locator and the C2 parenthetical were amended afterwards, and that the C17 cell was written at 03:05–03:10Z. The signed C2 verdict (`EXISTS-FULL`) is overridden by an unsigned concordance (`EXISTS-PARTIAL`). §10 reports this accurately, so the paper is not misleading; the deposit should carry the sheet as originally frozen next to the amended one.

**F9 (minor) — REPRO §2, GATE concordance, versus §7/§11.** On the q=7, x=25, ρ=5 exclusion run the records say it "leaves only the C0-invariant classes" and "the re-run settled" it. The paper correctly says "uncertified", a single machine-A run, with the shipped run of the same command ending UNKNOWN. Align the records with the paper's wording.

**F10 (informational) — notation.** Remaining clashes: κ (Lemma 4.2) against κ_0 (§4); a (spread line), a_d (linear form), a_0 (field element); S (Singer cycle), S_0/S_1 (ray sets), 𝒮(z); d as direction and as root count in (P6); c_0 (constant) against C_0 (group). None causes an ambiguity in a proof.

**F11 (informational) — Acknowledgements.** The canonical paragraph says the assistant "was used to write the Lean proofs" and "Every formalised statement is checked by the Lean kernel" in a paper with no Lean. The scope sentences neutralise it, but it reads as a contradiction.

**F12 (informational) — §9.1, LAYER13.** The blind restatement predates the changes to Lemma 5.2, Theorem 1.4, Remark 8.4 and Problem 8.2, and was written by one of the reviewing families. This is disclosed; the reconciliation is by audit only (see F2 for its coverage).

**Checked, no issue:**

- **(A) Mathematics.**
  - §3: Lemma 3.1 (sign, q≡−1 mod r); Theorem 1.2(a),(b) and the C/C_0 consequences; Lemma 3.2 (r | q²+1, order 4, lift, irreducible characteristic polynomial, centraliser, conjugacy); Corollary 1.3(a)–(c). Both q-lists are correct (5, 17, 257, 65537; 5, 13, 41, 61, 181, 313, 421), and the q=2 case holds.
  - §4: the model (rays, C_0-orbits, σ, ω, e, eq. (3)); Lemma 4.1 (ray counts, nondegeneracy, q²+1 points, tangents exhausted); Lemma 4.2 (κ≠0 via N(s/t)≠1, at most two γ, part (iii) via ν(b)); eq. (4).
  - §5: Lemma 5.1 (four-line count gives 2q); Lemma 5.2 (both identities; norm sum −η(N(z))); Lemma 5.3 (count (q−1)/2); Lemma 5.4 (both cases); eq. (5) on all three kinds of lines; Theorem 1.4(a),(b) and uniqueness.
  - §6: Lemma 6.1 (c_3); Lemma 6.2 (A=2(q+1)q², T≤−2(q+1)+2q(q+1)(q−1), (A−T)/2≥(q+1)², the Weil hypotheses); Lemma 6.3 (factor ½); Theorem 1.1 (w=w_*, both cases, 4(q+1) distinct classes, reduction via Lemma 3.2); Remark 6.4.
  - §8: Remark 8.1 (the displayed identity, the cancellation, h(o), ϑ); Problem 8.2 residues ({0,1,7,8} at q=13, {4,5} at q=7, ρ↦1−ρ); Remark 8.4 (counts, six comparison values, coincidence only at q=3).
  - Edge cases q=3, 5, 9, 25, odd squares, characteristic 3, q≡1 mod 4: fine, except the (P3) parenthetical in F1.
- **(B) Prose versus code.** The §7 description matches `pgm.py`, `census.py`, `parts.py` (T patterns alone; spread lines classed `Y`), `relaxed.py`, `identities.py`, `structure_check.py` (q(q²+q) iterations, item (3) not implemented), `jlines.py`, `yspan.py` (domains of m, rank outside the PASS flag), `bd_check.py`, `excl.py`. Every §7 number matches the shipped logs and NUMBERS.md, including the q+2 counts, the pattern counts and the value distributions. The `full.log` gap (q=3, 7, 9) is disclosed and re-run. The `maxsol` cap in `pgm.solve` would surface as UNFINISHED, not as a silent truncation.
- **(C) Verification record.** 58/58 hashes, `run_check.sh`, timings, heavy-run statuses, the independent re-implementation (prime q, q=3,5,7 only, external identification, numerical pruning), the controls, the not-re-run list and §9.6 agree with the records, apart from F2–F4 and F9.
- **(D) Apparatus.** The 20 numbered statements, equations (1)–(5), sections 1–11 and subsections 9.1–9.6 have unique numbers and every cross-reference resolves. The paper's numbers agree with NUMBERS.md (323 = 184 + 139 odd prime powers below 2000; 80 up to 349; 30 up to 101; 18 up to 49).
- **(E) Prior art.** §10 is scoped consistently with the gate plus concordance. The "what is claimed" sentence is a justified subset of the NONE-FOUND rows (C6, C18, C19, C21 omitted with reasons). Counts match SCOUT and the coverage limits are stated. The attribution of Theorem 1.2 (part (a) to [Bcoll, Theorem 6.5], part (b) elementary) is accurate.
- **(F) Presentation.** The abstract is about 230 words with no citations; every reference is cited and every citation has a reference; British spelling throughout; no machine or host names in the paper. See F7 and F11 for the version-token and AI-paragraph points.
- **(G) Limits.** §11 and §9.5 state plainly what is proved, that there is no Lean formalisation, that the computations are finite confirmations, that the CP-SAT runs are uncertified, and that [Bcoll] and [B25] are not peer reviewed.