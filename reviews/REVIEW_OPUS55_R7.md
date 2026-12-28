**Verdict: minor revision.** I found no mathematical error in any numbered statement or proof; the remaining defects are in presentation, notation, front matter and the verification record, and they overstate or confuse matters only slightly.

**(A) Mathematics.** I checked the following and found no issue:
- Lemma 3.1: the congruence χ ≡ x−ρ (mod r) from q ≡ −1.
- Theorem 1.2(a),(b): semiregularity of H on Σ with kernel K₀, and the gcd ∈ {1,2} consequences.
- Lemma 3.2: λ^r = 1 ⇒ λ = 1, irreducibility of A₁, centraliser F[A₁]*, conjugacy.
- Corollary 1.3: both q-lists re-derived; the q = 2 case of (b) holds.
- §4: orders of C and C₀, ν on F*, σ = a₀, and eq. (3).
- Lemma 4.1: ray counts, ellipticity via the q²+1 count, the q+1 tangents.
- Lemma 4.2: the formula κγ⁻¹ + κ^qγ, and κ ≠ 0 via N(s/t).
- Lemmas 5.1–5.4: the four-line count, the side-dependence, the count over the q−1 lines, and the use of (P5) on the (q+1)/2 directions of P₁ against (q−1)/2 points.
- Eq. (5): the three kinds of lines.
- Lemma 6.1: parity (q+1)/2 − [o∈Y] ≡ (q+1)/2 + [o∈Y].
- Lemma 6.2: A = 2(q+1)q², the pair contributions, the Weil bound 2q per pair, and (A−T)/2 ≥ (q+1)².
- Lemma 6.3, and the proof of Theorem 1.1.
- Remark 8.4: n_R, n_P, the six values, equality only at q = 3.
- Edge cases q = 3, 5, 9, 25 and characteristic 3: nothing case-dependent.

1. **F1 (minor) — §5, proof of Lemma 5.2.** The symbol d is reused inside the proof: "counting the q−1 solutions of y²−D=d², i.e. (y−d)(y+d)=D". Here d is a field element, while the same sentence's lemma uses d for a direction. Fix: rename the field element (e.g. δ).

2. **F2 (minor) — §§3–5, notation.** Several symbols are overloaded:
   - a denotes the spread line PG(L); a_d and a_o denote linear forms; a₀ denotes an element of L.
   - κ₀ = (x−ρ)/(q+1) in §4, while κ = βs+β^qt^q in Lemma 4.2.
   - ε denotes the sign, ε_o is a sign indexed by a direction, and e denotes a non-square.

   None of these is wrong, but together they impede a line-by-line check. Fix: rename the spread lines (e.g. ℓ_a, ℓ_{a'}), and rename κ₀.

3. **F3 (minor) — §1, the torus paragraph.** The sentence "The same argument shows that the torus T₂ … stabilises only the empty set and the set of all lines" has three problems:
   - It forward-references a, a′ from §4.
   - It states a result without a number.
   - The condition N(b) = N(c) plays no role in the argument; only K₀ ≤ T₂ is used.

   Fix: move it to §3 as a numbered remark after Theorem 1.2, and note that only K₀ ≤ T₂ is used.

4. **F4 (minor) — Problem 8.2.** The sentence "The first case not covered by Corollary 1.3(c), by [B25] or by the searches of §7 is q=13" treats q = 7, order 5, as covered. That case rests only on an uncertified CP-SAT INFEASIBLE and on a non-peer-reviewed preprint. Fix: write "covered (for q=7 only subject to the uncertified run and the preprint [B25])".

**(B) Prose versus code.** I checked the model (Z/M, q+1 base lines), solve() (one equation per pattern, total weight, residues via gm_ok, k₀ ≥ k_i, quad), parts.py, relaxed.py, yspan.py (FFT, the domains of (b)/(c), floating-point rank), bd_check.py (a)–(d), excl.py and census.py's step. Every §7 count matches the shipped logs and NUMBERS.md, including:
- the q+2 normalised solutions (2 BD with max on Q, q complements);
- 4(q+1) unnormalised solutions for q ≤ 19;
- 12579 at q = 5;
- the full.log gap, which is disclosed.

5. **F5 (informational) — §7, group C.** "The group C gives no solution for odd q≤49" is a check of a statement already proved by Theorem 1.2 (Corollary 6.6 for odd q). Its evidential weight for q = 3, 7, 9 rests solely on the re-run. Fix: none required; optionally say it is a consistency check of Theorem 1.2.

**(C) Verification record.**

6. **F6 (minor) — §9.1.** "four automated reviews (different model families)" is not accurate: two of the four reviewers (Opus, Fable) are `claude-*` models, per REVIEW_TRIAGE.md. Fix: write "four automated reviewers (three vendors)", or name the overlap.

7. **F7 (minor) — §9.2 / run_suite.sh.** For the order-17 stage, the deposited driver is not the command run on machines A and B. The machines ran a loop stopped after x = 68; the four `xonly` runs were made on machine A only. The paper discloses this, but "Every computation claimed in §7 was then re-run … on both machines with the commands … recorded in REPRO.md §2" reads as uniform. Fix: qualify that sentence at the point where it is made.

8. **F8 (minor) — STATEMENT_SHEET vs LAYER14.** The two records attribute eq. (4) to different checks: the sheet cites `identities.py` (T2), while LAYER14 row 4 cites (M). Fix: align both on (M) for the ray pattern and (T1)/(T2) for the summed identities.

9. **F9 (informational) — §9.3.** The independent program confirms counts and n_P distributions for prime q ≤ 7 only, and its LP pruning is uncertified. The text says so; the abstract's "confirmed … for q≤31" relies on the shipped CP-SAT alone. No fix needed beyond what is stated.

**(D) Statement apparatus.** I checked both inventories (20 numbered items; equations (1)–(5); §§1–11 and §§9.1–9.6). All cross-references resolve and no duplicate or stale numbering remains. I found no issue beyond F8.

**(E) Prior art.** The "what is new" sentence matches the gate's NONE-FOUND contribution rows. The C2 concordance (EXISTS-PARTIAL) is reflected in §1 and §10, and the attribution of Theorem 1.2(a) to [Bcoll, Theorem 6.5] is accurate.

10. **F10 (minor) — records, GATE/SCOUT/NOTES chronology.** The records contradict each other on dates and details:
   - NOTES.md dates its "Second session" to 26 December after a first session on 27 December.
   - It gives Mathlib commit d7415179 with "7 terms", whereas SCOUT says "six terms" at 4d615969.
   - GATE row C17 cites REPRO.md, which did not exist at the freeze.

   These are disclosed piecemeal but not reconciled. Fix: add one reconciliation line to SCOUT §0.

**(F) Presentation.**

11. **F11 (minor) — Acknowledgements.** "was used to write the Lean proofs" and "Every formalised statement is checked by the Lean kernel" appear in a paper with no Lean content. The scope sentence mitigates this, but the paragraph remains self-contradictory to a reader. Fix: if the house rule allows only the canonical text, at least move the scope sentence directly after the first sentence. The authors have declined this repeatedly; it is recorded here as a residual defect.

12. **F12 (minor) — Title block.** "Final version, 2026-12-28" is attached to a revision that is itself under review (r7). The supplement is pinned by 8 hex digits only. Fix: give the full hash inline, or point only to SHA256SUMS.

13. **F13 (informational) — supplement README.** The README says `run_check.sh` takes "about a minute"; the record measures 15 s. It also says "not checked by an expert", which still holds. Errata §16 frames the automated reviews as having superseded that status; the paper itself (§9.1) is accurate.

**(G) Limits.** §11, §9.5 and §9.6 state plainly:
- what is proved and what is not claimed;
- that there is no Lean formalisation;
- that the computations are finite confirmations only;
- that the CP-SAT runs carry no certificates;
- that [Bcoll] and [B25] are not peer reviewed.

No issue.

**(H) Other.** No further gaps found.