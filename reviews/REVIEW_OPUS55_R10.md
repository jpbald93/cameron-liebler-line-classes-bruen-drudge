**Verdict: minor revision.** I found no mathematical error in any numbered statement or proof. The remaining defects are a placeholder and stale pins, a few overstatements of what the Lean core establishes, and a Weil-hypothesis vacuity risk that the records do not address.

**(A) Mathematics.** Checked: Lemma 3.1, Theorem 1.2, Lemma 3.2, Corollary 1.3 and its q-lists, the §4 model, Lemmas 4.1–4.2, (4), Lemmas 5.1–5.4, (5), Theorem 1.4, Lemma 6.1, Lemma 6.2, Lemma 6.3, Theorem 1.1, Remark 8.4. No issue in the mathematics; details:
- Lemma 3.1: χ ≡ x−ρ (mod r) follows correctly from q ≡ −1.
- Lemma 6.2: A = 2(q+1)(q²−1) + 2(q+1) = 2(q+1)q²; T ≤ −2(q+1) + 2q(q+1)(q−1); (A−T)/2 = (q+1)² exactly.
- Lemma 5.3: the off-o sum is (q−1)(q−w(o))/2.
- Lemma 5.4: the P₁ count (q+1)/2 > (q−1)/2 gives the contradiction.
- Remark 8.4: the six comparison values coincide with (2q²+q−1)/2 only at q = 3.
- Corollary 1.3(b): the case q = 2 is fine.

**F1 (minor) — Title block.** "The Lean core is pinned at commit `PINSHA`" is an unfilled placeholder. §9.6 gives `bf56c8ac…`. The text pin is `records/frozen_revision_r10.txt`, but STATEMENT_SHEET, LAYER14 and LAYER15 reconcile against r9. REVIEW_TRIAGE records no review round on r10, which is the revision that added §9.6. A "Final version" carrying a placeholder pin is not citable. Fix:
- substitute the commit hash;
- reconcile all records to r10;
- state in §9.1 that the r10 additions (§9.6, abstract Lean sentence, §11) were not put through the automated review rounds.

**F2 (minor) — Abstract / §1 / §11, Lean scope.** The abstract says "A Lean 4 formalisation of §§4–6 proves Theorem 1.4 and Theorem 1.1 for C₀". §9.6 and LAYER14 show this is only partly true:
- Lemma 4.1 is partial (ray counts and the tangent identification are absent).
- Lemma 4.2(iii) in its Y(s,t) form is absent.
- Lemma 6.2 is formalised only in the weaker "S(z) ≠ 0" form.
- The "exactly the 4(q+1) classes" clause of Theorem 1.1 (distinctness and count) is not formalised.

Fix: say "formalises the main line of §§4–6 (with the omissions listed in §9.6) and the classification part of Theorem 1.1 for C₀, without the count 4(q+1)".

**F3 (minor) — §9.6, Weil hypothesis.** `theorem11C0_of_weil` assumes `WeilBoundSplit L`, whose Lean text is not reproduced in the paper or the records. If that definition is stronger than [LN, 5.41], it is false and the theorem is vacuous. Examples would be a mishandled θ(0) convention, multiplicities, or the "constant times m-th power" clause. The battery does not exclude this:
- the satisfiability layer leaves `theorem11C0_of_weil`, `weil3_of_weilBoundSplit` and `theorem11_only_if` unresolved;
- the only non-vacuity witness, `bd_PG33`, concerns the "if" direction.

Fix:
- print the definitions of `WeilBoundSplit` and `Weil3` in §9.6;
- give a side-by-side check against (P6);
- ideally add a kernel-checked instance (e.g. `Weil3 (GaloisField 3 2)` by computation) showing the hypothesis is satisfiable for some L.

**F4 (minor) — §9.6, `Check.lean` and the axiom statement.** The file header says "every axiom list must be `[propext, Classical.choice, Quot.sound]`". §9.6 says `nu_lineVec` uses only `[propext, Quot.sound]`. This is harmless, since it is a subset. Fix: reword either the header or §9.6 to "standard axioms only".

**F5 (informational) — Records.** Several records still describe a paper without a Lean core:
- GATE framing decision 7 and the timing disclosure ("no Lean core … none is planned");
- LAYER13 ("No Lean names exist for this paper");
- SCOUT ("No `.lean` file exists").

The remit itself also refers to a "no-Lean-core argument (§9.6)", whereas §9.6 now describes a Lean core. The post-gate addendum and stage 6 supersede these statements, but the originals are unmarked. Fix: add a one-line "superseded by the post-gate addendum" pointer at each place.

**(B) Prose versus code.** Checked: pgm.solve (residues by the [GM14] equality, kmax, total-weight row, k₀ = max, quad), parts.py (spread lines classified Y, as now stated), relaxed.py bounds, yspan.py (domains of (b) and (c), floating rank, PASS flag excludes rank), bd_check.py (d) sampled, structure_check.py items (1)–(2) only, excl.py droplast. The §7 numbers all match the logs and NUMBERS.md (q+2 for q ≤ 31; 4(q+1) for q ≤ 19; nomod q ≤ 11; T q ≤ 29; relaxed q ≤ 9; 12579; 30 q ≤ 101 with rank for q ≤ 31; 2(q+1) cases). The full.log gap at q = 3, 7, 9 is disclosed. No issue.

**(C) Verification record.** Checked: 58/58 checksums, run_check exit-status caveat, both comparator reports `ALL_STAGES_PASS`, heavy runs on machine A only (disclosed), independent re-implementation limited to prime q = 3, 5, 7 and sharing the algebraic model (disclosed), controls including the droplast limitation, the single uncertified 2410 s INFEASIBLE run. No overstatement beyond F2 and F3.

**(D) Numbers and statement apparatus.** Checked: 20 numbered statements, equations (1)–(5), §§1–11 and §§9.1–9.6. All cross-references resolve and there are no duplicate numbers. The STATEMENT_SHEET rows agree with the text. No issue beyond the r9/r10 pins in F1.

**(E) Prior art and novelty.** The "what is claimed" list equals the gate's NONE-FOUND contribution rows. Theorem 1.2 is attributed as part (a) = [Bcoll, Theorem 6.5], with part (b) proved in §3, matching the concordance. Lemma 3.1, Remark 8.4 and (P1)–(P6) are cited, not claimed. Coverage limits are stated. No issue.

**(F) Consistency and presentation.** British spelling, no host names, Φ/F clash resolved. The "Final version" token is retained under the house rule; the conflict is recorded and I do not press it. No further issue.

**(G) Limits and interpretation gap.** §11 states plainly what is proved, that CP-SAT carries no certificates, that the computations are finite confirmations, the Lean hypotheses, and that the companion preprints are not peer reviewed. No issue beyond F2 and F3.

**(H) Other defects.** Checked; none found.