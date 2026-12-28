**Verdict: minor revision.** I found no error in any numbered statement or proof; the defects are in exposition, consistency between sections, stale pins and placeholders in the verification records, and a few overstatements about what the computations show.

**(A) Mathematics.** I checked the following line by line:
- Lemma 3.1: the sign of the congruence χ ≡ x−ρ (mod r) is correct.
- Theorem 1.2 (a), (b) and the C/C0 consequences: correct, including the q-even case of "C stabilises nothing" via (b).
- Lemma 3.2 and Corollary 1.3: correct. Zsigmondy has no exceptions for n = 4. The q-lists are correct: (q²+1)/2 is composite for q = 7, 13, 17, 23, 27, 31. Corollary 1.3(b) holds at q = 2.
- Section 4, Lemma 4.1 and Lemma 4.2: correct; κ ≠ 0 holds because N(s/t) is a non-square.
- Lemmas 5.1–5.4: correct, including the count (q−1)/2 in Lemma 5.3. In the second part of Lemma 5.4, the (q+1)/2 points of P1 all avoid the zeros o, o′ ∈ P0, so (P5) gives the contradiction.
- Equation (5): correct, with the three kinds of lines checked.
- Lemma 6.1: c3 ≡ (q+1)/2 + x − ρ (mod 2) is correct.
- Lemma 6.2: correct.
  - The contributions are 2(q+1)(q²−1) from γ′ = ±γ and 2(q+1) from the other pairs, so A = 2(q+1)q².
  - The Weil step has d = 3, giving 2q per pair, so T ≤ −2(q+1) + 2q(q²−1).
  - Hence (A−T)/2 ≥ (q+1)(q+1).
- Lemma 6.3 and the proof of Theorem 1.1: correct, including w_*, the complement identity 2 − 2χ_Sec − χ_Tan = 2χ_Ext + χ_Tan, and the distinctness of the 4(q+1) classes via the zero set of c − c∘σ.
- Remark 8.4: all six comparison values are correct, and the only coincidence, with (q+1)(q+2)/2, occurs exactly at q = 3.

Findings in this category: F1–F2.

1. **F1 (minor) — Lemma 4.1, proof.** The proof says "its zero set Q_d has q²+1 points (see the proof of Theorem 1.4)". The proof of Theorem 1.4 only repeats this assertion and gives no count, so the reference is circular.
   - Fix: count directly. ν: K*→L* is (q²+1)-to-1, so (q−1)(q²+1) vectors have ν(v) ∈ d∖{0}, which gives q²+1 points.
   - Also add one sentence: among quadrics of PG(3,q), the point count q²+1 occurs only for the elliptic quadric. A cone has q²+q+1 points, a hyperbolic quadric (q+1)², a plane pair 2q²+q+1, a conjugate plane pair q+1.

2. **F2 (minor) — Lemma 5.2, last sentence.** "Every such line with direction in P0 (resp. P1) contains a non-square (resp. a square)" is weaker than what the proof shows. The proof shows that every affine line not through 0 contains both squares and non-squares: a constant sign would give a sum of ±q ≠ ∓1.
   - Fix: state the stronger, symmetric fact. This also simplifies the uses in Lemma 5.3 and Theorem 1.4.

**(B) Prose versus code.** I checked the model (Z/M with base lines), the per-pattern equation, gm_ok against [GM14], the total-weight equation (matches pgm.solve), symm, quad, the parts.py T/Y classification, relaxed.py, excl.py (all 16 ρ = 5 classes are excluded unrotated) and yspan.py (a)–(d). All logs match NUMBERS.md and §7. Findings: F3–F5.

3. **F3 (minor) — §7, first bullet.** "(… $q+1$ each in $q+1$ Singer rotations)" is wrong or garbled. There are 2(q+1) Bruen–Drudge classes forming one S/C0-orbit, and 2(q+1) complements forming another. The counts q+2 = 2 + q follow because the maximum lies on 2 rays and on q rays respectively.
   - Fix: "2(q+1) each, forming one orbit each of S/C0 of order 2(q+1)".

4. **F4 (minor) — §7, identities bullet.** "`structure_check.py` tests its (1) and (2) for every second point" is misleading. The code loops over every point e ≠ 0 and tests the line through ⟨1⟩ and e.
   - NUMBERS.md calls the iteration counts 36, 150, … "non-spread lines through a point". At q = 3 these are 12 distinct lines met q = 3 times each.
   - Fix: "for every point e ≠ ⟨1⟩, i.e. each of the q²+q non-spread lines through ⟨1⟩ q times". Correct NUMBERS.md accordingly.

5. **F5 (minor) — Problem 8.2 versus §§7, 9.2, 11.** Problem 8.2 says "x=25 by the re-run of §9.2", i.e. that x = 25 is excluded. §9.2 and §11 call this an *uncertified* CP-SAT INFEASIBLE.
   - Fix: "and x=25 by an uncertified CP-SAT run (§9.2) and by [B25]". Note also that [B25] is an unrefereed preprint of the author's.

**(C) Verification record.** I checked: 58/58 hashes; run_check.sh (it prints FAIL but exits 0, which is disclosed); ALL_STAGES_PASS on both machines; the heavy runs on machine A only; the independent re-implementation (prime q = 3, 5, 7 only; it shares the model; LP pruning is numerical); and the controls. Findings: F6–F8.

6. **F6 (minor) — front matter and §9.1.** The paper says "the text is pinned in `records/frozen_revision_r1.txt`", but REVIEW_TRIAGE records revisions r2 and r3 with different hashes. The text under review is therefore not r1.
   - LAYER14 and LAYER15 also say they audit r1. LAYER14's "Final-text reconciliation" is still the placeholder "(To be appended at the final revision)".
   - §9.1 nevertheless claims "with final-text reconciliation sections".
   - Fix: pin the current revision, write the reconciliations, or delete the claim.

7. **F7 (minor) — §9.1.** §9.1 says the cited inputs are taken from "[Bcoll] and [LN] (read in full text)". LAYER14's coverage limits say [LN] "[was] not re-read line by line for this paper".
   - Fix: make the two consistent, e.g. "[LN, Theorem 5.41] checked as quoted".

8. **F8 (informational) — §9.2.** "admits only whitelisted differences" overstates compare_logs.py. For the census stages, allow_other_q=True silently admits any extra q-blocks.
   - Fix: say so, or tighten the comparator.

**(D) Numbers and apparatus.** All 20 numbered items, equations (1)–(5) and §§1–11 with subsections 9.1–9.6 resolve. There are no duplicate numbers and no stale numbering; the numbers agree with NUMBERS.md apart from F4. No further issue.

**(E) Prior art.** The §1 and §10 "what is new" lists match the gate's NONE-FOUND contribution rows. Theorem 1.2 is correctly marked EXISTS-PARTIAL, with (a) attributed to [Bcoll, Theorem 6.5] and (b) proved in §3. The search record counts match SCOUT.md, and the coverage limits are stated. No issue.

**(F) Presentation.** Findings: F9–F10.

9. **F9 (minor) — front matter.** "Final version, 2026-12-28" is a version token, which the house rules given in the remit prohibit. It has been declined twice citing a format checker.
   - Fix: the editor should resolve the conflict between the remit and the checker. Otherwise remove the token.

10. **F10 (minor) — Acknowledgements.** The paragraph says the assistant was used "to write the Lean proofs" and that "Every formalised statement is checked by the Lean kernel", in a paper with no Lean content. This is confusing despite the scope sentences.
    - Fix: if the canonical text must stay, move the scope sentence first.

**(G) Limits.** §§9.5, 9.6 and 11 state plainly that the result rests on the prose proofs, that there is no Lean formalisation, that the CP-SAT runs carry no certificates, and that [Bcoll] and [B25] are not peer reviewed. The only exception is Problem 8.2 (F5). No further issue.

**(H) Other.** Checked: (P5) via the substitution μ = 1/λ, (P3) counts, the order (q+1)² of the torus T2, and the excl.py normalisation and complementation (ρ ↦ 1−ρ, so {4, 5} for x = 25). No further issue.