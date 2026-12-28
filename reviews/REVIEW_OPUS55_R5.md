**Verdict: minor revision.** I found no mathematical error in any numbered statement or proof. The remaining defects are in presentation, the verification and record apparatus, and house-format compliance.

**(A) Mathematics.** I checked the following and found no issue:
- Lemma 3.1, including the sign of the congruence and the use of q ≡ −1 (mod r).
- Theorem 1.2(a) and (b): the semiregular action on Σ, and the C and C0 consequences via gcd(q²+1, q+1) ∈ {1, 2}.
- Lemma 3.2: r | q²+1, ord_r(q) = 4, the lift of order r, the irreducibility of A₁, the centraliser F[A₁]*, and conjugacy. Zsigmondy has no exception at n = 4.
- Corollary 1.3, including both q-lists. The odd list q = 3, 5, 9, 11, 19, 25, 29 is correct; q = 7, 13, 17, 23, 27, 31 fail.
- The §4 model and eq. (3).
- Lemma 4.1: the rays are pairwise distinct, the 2(q+1) lines ℓ(s,t) are exactly the tangents at the two points of a∩Q_d, and ellipticity holds.
- Lemma 4.2: κ ≠ 0 via N(s/t) being a non-square, and a₀^{2q} = η₀.
- Eq. (4).
- Lemma 5.1: the four-line ray count checks, with each special ray carrying 2 points in total.
- Lemma 5.2, including the completed-square sum −η(N(z)).
- Lemma 5.3: the count (q−1)/2·(q − w(o)).
- Lemma 5.4: (q+1)/2 > (q−1)/2 values in the two-o case, and the parity contradiction in the O = ∅ case.
- The proof of Theorem 1.4: all three kinds of lines in (P4).
- Lemma 6.1: the parity of Σ_Y k⁺.
- Lemma 6.2: ψ(−1) = 1, A = 2(q+1)(q²−1) + 2(q+1) = 2(q+1)q², T ≥ −2(q+1) − 2q(q²−1), and (A−T)/2 ≥ (q+1)².
- Lemma 6.3, including the factor ½.
- The proof of Theorem 1.1: Σ_Y w_* and M^⊤(2/(q+1)·𝟏) = 2.
- Remark 8.4: (2q²+q−1)/2 coincides with one of the six values only when q² − 2q − 3 = 0, that is q = 3.

**Findings**

1. **F1 (minor) — §1, paragraph after Theorem 1.2 (torus T₂).**
   - **Problem:** The text asserts without proof that "it fixes the two skew lines a, a′ of Σ defined in §4" and that T₂ "stabilises only the empty set and the set of all lines". This forward-references §4. It also silently identifies L⊕L with K = L⊕ωL, so that the diagonal K₀ is the spread kernel.
   - **Why it matters:** This is a claim not covered by any numbered statement, the gate or §10.
   - **Fix:** Either move it after §4 as a one-line remark citing Lemma 3.1 with the identification L⊕L = L⊕ωL stated, or delete it.

2. **F2 (minor) — Lemma 5.2, proof.**
   - **Problem:** The letter t is reused as the summation variable in "η(N(z))∑_t η(t²−D)", while t is a ray representative in the statement. Similarly, κ in Lemma 4.2 clashes with κ₀ in §4.
   - **Fix:** Rename these local variables.

3. **F3 (minor) — §7 "Identities" bullet.**
   - **Problem:** The bullet says Lemma 5.2 "(the two affine-line identities)" was tested. `identities.py` (T2) tests only the first identity. (T3) tests the difference identity of Remark 8.1, not the second identity of Lemma 5.2.
   - **Fix:** Say "the first identity of Lemma 5.2 (the second by symmetry) and the difference identity of Remark 8.1".

4. **F4 (minor) — §7, group-C sentence and `full.log`.**
   - **Problem:** The README states that `full.log` was "written by an earlier version of the solver". The paper and §9.2 do not mention this, although the re-run with the current code reproduces every line.
   - **Fix:** Add one clause to §7 or `SUPPLEMENT_ERRATA.md`.

5. **F5 (minor) — Abstract.**
   - **Problem:** "confirmed by an exhaustive computer enumeration for q ≤ 31" omits that the CP-SAT runs carry no certificates. That qualification appears only in §§9.5 and 11.
   - **Fix:** Insert "(uncertified CP-SAT)".

6. **F6 (minor) — §9.1, blind restatement.**
   - **Problem:** §9.1 says the blind restatement "is reconciled on the final text". `LAYER13_BLIND.md` itself states that round-2/3 wording changes were not put through a second blind restatement: Lemma 5.2's last sentence, the fixed-form clause of Theorem 1.4, Remark 8.4 and Problem 8.2.
   - **Why it matters:** The current wording overstates the check.
   - **Fix:** State that these statements were reconciled by audit, not blind-restated.

7. **F7 (minor) — §9.1, "reviewed independently by four model families".**
   - **Problem:** The reviewers are automated systems from the same remit pipeline. "Independently" invites the reading "independent referees", even though the next sentences correct it.
   - **Fix:** Say "four automated reviews (different model families)".

8. **F8 (minor) — `STATEMENT_SHEET.md`, stale rows.**
   - **Problem 1:** The Remark 8.4 row says "a complement at q=3". The final text explicitly does not assert the q = 3 case.
   - **Problem 2:** Row (3) still writes "ν(l + εl′)", although the element is now ω.
   - **Problem 3:** Row (2) says "cited [BD99]", whereas (P3) now proves (2) in one line.
   - **Why it matters:** The sheet claims final-text reconciliation.
   - **Fix:** Correct the three rows.

9. **F9 (minor) — `LAYER14.md`, row 7.**
   - **Problem:** The row claims [Bcoll, Theorem 6.2] is "used through Cor 1.3". The proof of Corollary 1.3 uses only Theorem 1.2, Lemma 3.2 and Theorem 1.1.
   - **Fix:** Delete the phrase.

10. **F10 (minor) — `SCOUT.md` §5.**
    - **Problem:** §5 lists Remark 8.1 and Problems 8.2–8.3 under "May claim as new". The paper, correctly, does not claim them, and `LAYER15_CLAIMS.md` says they are not contributions.
    - **Fix:** Align SCOUT §5 with the paper.

11. **F11 (minor) — Front matter.**
    - **Problem:** "*Final version, 2026-12-28 …*" is a version token, which the house rules in the remit forbid. Triage declined to remove it, citing the format checker.
    - **Why it matters:** The two rule sets conflict and should not be resolved silently.
    - **Fix:** Remove the token, or record the rule exception in the paper's verification section rather than only in the triage.

12. **F12 (minor) — Acknowledgements.**
    - **Problem:** The paragraph opens "used to write the Lean proofs" and asserts "Every formalised statement is checked by the Lean kernel", for a paper with no Lean content. The scope sentences correct this, but the paragraph reads as self-contradictory.
    - **Fix:** Use the canonical paragraph with a scope sentence placed first, or obtain a house exemption.

13. **F13 (informational) — `compare_logs.py`.**
    - **Problem:** `is_q23_or_q25` is dead code.
    - **Problem:** The `allow_other_q=True` convention means a reproduced block for a q absent from a given shipped file is never checked against that file. It is covered only if another stage contains that q, which does hold for the current stage set.
    - **Fix:** Say this in §9.2.

14. **F14 (informational) — §9.3 / `indep_bd.py`.**
    - **Assessment:** The row-space reduction is correct: averaging c over C0 shows z ⊥ ker A is equivalent to a C0-invariant class. The re-implementation covers only prime q = 3, 5, 7, and identification with BD classes rests on n_P distributions. This is stated correctly; no overstatement found.

**Category summaries**

- **(B) Prose versus code.** Checked the model, the equation per pattern, the modular filter, k₀ = max, `quad`, the T/Y classification, `yspan` (a)–(d), `bd_check` (a)–(d), `excl.py`, and all §7 numbers against the logs and `NUMBERS.md`. No issue beyond F3 and F4. The residue-divisibility test in `solve` is vacuous because (q+1) | M; this is harmless.
- **(C) Verification record.** Checked the 58 hashes, `run_check.sh`, both comparison reports, the heavy-run statuses and the controls against `negctl.log`. No issue beyond F6, F7 and F13.
- **(D) Numbering and cross-references.** All 20 numbered items, equations (1)–(5) and §§1–11 / 9.1–9.6 resolve; there are no duplicates. Records are addressed in F8 and F9.
- **(E) Prior art.** The "what is claimed" sentence matches the gate's contribution rows, and C2 is correctly reassessed as EXISTS-PARTIAL. The only issue is F10.
- **(G) Limits.** §§9.5, 9.6 and 11 state the uncertified solver, the absence of Lean, finite confirmation only, and the unrefereed preprints. No issue.