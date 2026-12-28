**Verdict: minor revision**. The mathematics checks out line by line; the remaining defects are in presentation, house-format compliance, record consistency and one disclosure contradiction.

**(A) Mathematics.** Checked: Lemma 3.1 (sum over orbits ≡ 0 mod r, hence χ ≡ x−ρ using q ≡ −1); Theorem 1.2(a),(b) (the order-r element lies in K₀, is fixed-point-free and fixes every spread line; semiregular action on Σ; gcd(q²+1,q+1) ∈ {1,2}); Lemma 3.2 (lift of order r, irreducible characteristic quartic, centraliser F[A₁]*, uniqueness and conjugacy); Corollary 1.3. The q-lists were recomputed: (q²+1)/2 = 5, 13, 41, 61, 181, 313, 421 for q = 3, 5, 9, 11, 19, 25, 29, composite for 7, 13, 17, 23, 27. For q even, q²+1 is a Fermat prime, giving 2, 4, 16, 256. Also checked:
- equation (3), Lemma 4.1 (ray counts 2 + 2·(q−1)/2 = q+1; tangency; the q+1 tangents), Lemma 4.2 (κ ≠ 0 via norms; −e·s/t a square);
- equation (4), the four-line partition of Lemma 5.1(ii), the reindexing in Lemma 5.2, and the count (q−1)/2 in Lemma 5.3;
- Lemma 5.4: the parity contradiction when O = ∅; for o ≠ o′, (P5) leaves only (q−1)/2 points of each sign versus |P₁| = (q+1)/2;
- equation (5) and the three kinds of line in the (P4) step; the parity constant c₃ in Lemma 6.1;
- Lemma 6.2: the diagonal pairs give 2(q+1)(q²−1) and −2(q+1); the off-diagonal pairs give 2(q+1); A = 2(q+1)q²; the Weil step on (q+1)(q−1) pairs; (A−T)/2 ≥ (q+1)(q²+1−q²+q) = (q+1)²;
- Lemma 6.3 (factor ½ from the pairs ±γ); Theorem 1.1 (w_* sums, 2 − (2Sec + Tan) = 2Ext + Tan);
- Remark 8.4: the six values are recomputed, and (2q²+q−1)/2 = (q+1)(q+2)/2 only at q = 3;
- Problem 8.2: the residues {0, 1, 7, 8} mod 14 are recomputed.

No false statement and no proof gap was found. Remaining points are minor.

1. **F1 (minor) — §2 (P3).** The parenthetical "the tangents through P form a conic and the sign is the quadratic character of a nondegenerate binary form, taking each value (q−1)/2 times" is not right as written.
   - The tangents through P ∈ Q are the q+1 lines of the tangent plane through P, i.e. a pencil, not a conic.
   - "Each value (q−1)/2 times" (total q−1) does not match the claimed (q+1)/2 + (q+1)/2 split of q+1 tangents.
   - The double count N₊ = N₋ only needs "each off-Q point lies on q+1 tangents", which the text also gives; the faulty parenthetical can simply be deleted.
   - Fix: delete it, or replace it with a correct computation. For example, with Φ = x₀x₁ − a x₂² − b x₃² and P = ⟨e₀⟩, the tangent through P with direction (0,0,y₂,y₃) has off-Q points with Φ = −(a y₂² + b y₃²). A nondegenerate anisotropic binary form takes square and non-square values on (q+1)/2 points of PG(1,q) each.

2. **F2 (minor) — §5, Lemma 5.4 and the proof of Theorem 1.4.** The case o ∈ P₁ is handled only by "by the symmetry of Lemmas 5.1–5.3 in a and a′". The symmetric form of Lemma 5.3 swaps S₀ and S₁ and uses the second identity of Lemma 5.2.
   - Fix: state once which identity and which part of Lemma 5.2 ("P₁-lines contain a square") is used when o ∈ P₁.

3. **F3 (minor) — notation, §§3–6.** Several symbols are overloaded or run together:
   - "a" denotes the spread line, a₀ ∈ L and the forms a_d;
   - κ denotes both κ₀ (§4) and κ (Lemma 4.2);
   - S is the Singer cycle, S₀/S₁ are ray sets and 𝒮(z) is a character sum;
   - η, η₀, η_L are close together.
   - Fix: rename at least the spread lines (e.g. α, α′) and the κ in Lemma 4.2.

**(B) Prose versus code.** Checked:
- the model in pgm.py (Z/M, base lines, per-pattern equation, bounds 0 ≤ k ≤ k_max, total-weight equation, modular filter, `symm`, `quad`);
- census.py's x-range, including that only (q²+1)/2 is searched for group C;
- the parts.py T/Y classification, with spread lines classed `Y`;
- relaxed.py (T patterns only, bounds [−q, 2q], all residues);
- the identities.py items, and the structure_check.py iteration count q(q²+q) = 36 at q = 3;
- yspan.py (a)–(d), with the rank taken on a subset of the sets plus rotations;
- bd_check.py (a)–(d), including the `other[::3]` sample; excl.py; the logs against NUMBERS.md (q+2, 4(q+1), 12579, 839 s and 1062 s).

4. **F4 (minor) — §7, "q+2 distinct normalised solutions".** The argument needs the 2(q+1) rotations of each class to be pairwise distinct, so that the count of maximising coordinates equals the count of normalised rotations. This holds because S/C₀ acts regularly on the 2(q+1) classes of each family, but it is not said.
   - Fix: add "(the rotations are pairwise distinct since the 4(q+1) classes are distinct, Theorem 1.1)".

**(C) Verification record.**

5. **F5 (minor) — §9.2, comparator whitelist.** The text lists the whitelisted differences as "the cut-off q=29 header …, the x=25 block of small.log, the q=3,7,9 blocks of full.log, the excluded-only runs". However, compare_logs.py also allows the shipped q = 23 and q = 25 blocks of `enum_all_first_run.log` to be missing (`{'23','25'}`), and it skips extra q-blocks for all census and parts stages (`allow_other_q=True`).
   - Fix: list these allowances in the whitelist sentence.

6. **F6 (minor) — title block and records versus REVIEW_TRIAGE.** The paper is labelled "Final version" and pins `records/frozen_revision_r8.txt`, but REVIEW_TRIAGE shows round r8 as "(filled on dispatch)". STATEMENT_SHEET still heads its reconciliation "(r6)", and triage Opus R1 F12 cites `frozen_revision_r6.txt`.
   - Fix: align every record to the single final pin and complete the r8 row after the round closes.

The other §9 claims were checked and are supported:
- 58/58 checksums; ALL_STAGES_PASS on both machines;
- the heavy-run statuses; the negctl log (the witness check is algebraic, the droplast vector is non-normalised);
- indep_bd.py restricted to prime q and to q = 3, 5, 7, with identification correctly stated as external;
- the §9.6 argument.

No overstatement was found beyond F5.

**(D) Numbers and the statement apparatus.** Checked: 20 numbered statements, equations (1)–(5), §§1–11 and 9.1–9.6. No duplicate numbers; every cross-reference resolves; the STATEMENT_SHEET rows match the text; the §7 and §9 numbers match NUMBERS.md and the logs. No issue.

**(E) Prior art and novelty.** Checked: the "what is claimed" sentence names exactly the claim-type NONE-FOUND rows (C1, C4, C7–C17). The C2 concordance (EXISTS-PARTIAL) and C3 are reflected correctly. Theorem 1.2(a) depends on an unrefereed preprint only nominally, since Lemma 3.1's proof is printed in full. The search counts and coverage limits match SCOUT.md. No issue.

**(F) Consistency and presentation.**

7. **F7 (minor) — Acknowledgements versus §9.6.** "A large-language-model AI assistant was used to write the Lean proofs" and "Every formalised statement is checked by the Lean kernel" sit next to "no numbered result … has a Lean formalisation" and "The deposit records no `.lean` file". A reader cannot tell which Lean proofs are meant.
   - Fix: if the house paragraph must stay verbatim, add an explicit sentence such as "no Lean proofs were written for this paper". Otherwise drop the Lean clauses.

8. **F8 (minor) — front matter, house format.** The remit forbids a version token, but the title block carries "Final version, 2026-12-28", a backticked hash pin and record paths.
   - This conflict has been declined repeatedly on the authority of the format checker. The conflict between the remit and the checker should be resolved editorially rather than left recorded in §9.1 as a "Format note".

The abstract (about 230 words, no citations), British spelling and the reference list (all cited, all present) were checked; no issue.

**(G) Limits.** Checked: §11 and §9.5 state what is proved, the absence of certificates, the finite range of the computations, the unrefereed status of the companion preprints and the absence of any human referee. No issue.

**(H) Other defects.** None beyond the above.