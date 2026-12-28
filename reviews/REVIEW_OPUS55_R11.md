**Verdict: minor revision.** I found no mathematical error in any numbered statement or proof; the remaining defects are overstatements in the verification record, stale or inconsistent records, and one inaccurate sentence in §7.

**(A) Mathematics.** Checked line by line, including the edge cases q=3, 5, 9, 25 and characteristic 3:
- Lemma 3.1: from (1), qχ ≡ ρ−x and q ≡ −1 (mod r) give χ ≡ x−ρ.
- Theorem 1.2: (a) the order-r element lies in K₀ and is semiregular; (b) |H| coprime to q+1 forces |H| | q²+1, and |H| is odd for odd q.
- Lemma 3.2: the scalar on a lift is coprime-order, so the lift has order r; the characteristic polynomial is irreducible; the centraliser is F[A₁]*/F*; Zsigmondy has no exception for n=4.
- Corollary 1.3: both q-lists are correct.
- §4 model: ν(a₀v) = η₀ν(v); the C/C₀ preimage counts are right.
- Lemma 4.1: the rays, the tangency and the q+1 count are right.
- Lemma 4.2: the trace identity κγ⁻¹+κ^qγ, κ≠0 via the norm, and γ → −γ under α → a₀α are right.
- Lemma 5.1: the four-line count is 2Σu = 2q.
- Lemma 5.2: the completed square gives the norm sum ±1.
- Lemma 5.3: the count over the q−1 lines leaves only 0, (q−1)/2 or q−1.
- Lemma 5.4: (q−1)/2 < (q+1)/2 = |P₁| suffices against (P5).
- Theorem 1.4: the sums over the three kinds of lines and Radon inversion are right.
- Lemma 6.1: the parity c₃ is right.
- Lemma 6.2: A = 2(q+1)(q²−1)+2(q+1) = 2(q+1)q²; diagonal pairs contribute −2(q+1) to T; Weil with d=3 gives T ≤ −2(q+1)+2q(q+1)(q−1); then (A−T)/2 ≥ (q+1)².
- Lemma 6.3: the character decomposition is right.
- Theorem 1.1: w = w_*, M^⊤(2/(q+1)−1_Q) = 2χ_Ext+χ_Tan, and distinctness all hold.
- Remark 8.4: the coincidence occurs exactly when q²−2q−3 = 0, i.e. q=3.

No issue beyond F1.

1. **F1 (minor) — §7, "Parts of the system".** The sentence "The patterns with no singleton direction (lines tangent to no quadric and the spread lines) … in the proof they are used only after Theorem 1.4" is inaccurate.
   - Theorem 1.4 uses x = (q²+1)/2, i.e. Σu = q, which comes from Theorem 1.2(b).
   - Theorem 1.2(b) is the semiregular action on the spread Σ, so spread lines are used before Theorem 1.4.
   - Remark 6.4 is correct only because it lists "Σ_r u(r) = q" as a separate input.
   - Fix: say "lines tangent to no quadric are used only after Theorem 1.4; the spread enters earlier through x = (q²+1)/2 (Theorem 1.2(b))".

2. **F2 (minor) — §9.2.** "Every shipped line of every comparable stage appears in the re-run" is false as written.
   - `compare_logs.py` skips the q=23 and q=25 blocks of `enum_all_first_run.log` (`allow_missing_q={'23','25'}`).
   - The 21 lines it reports as "missing 0" therefore exclude those blocks.
   - Fix: add "except the non-result q=23 block and the q=25 header of `enum_all_first_run.log`, which the comparator skips".

3. **F3 (minor) — REPRO.md §5.** "Every finite result claimed in §7 is reproduced on both machines (ALL_STAGES_PASS)" overstates what was done.
   - The heavy runs were done on machine A only.
   - The q=7, x=25, ρ=5 INFEASIBLE was not reproduced at all: the shipped run ended UNKNOWN, and the result rests on a single uncertified 2410 s run.
   - Fix: qualify the sentence, and state in §9.2/§11 that this outcome is unreplicated.

4. **F4 (minor) — §9.3 / §1 abstract wording.** The independent re-implementation is called "independent", but it was written by the same AI assistant.
   - The acknowledgements say the assistant wrote "the Python checking scripts".
   - Its LP pruning is numeric, so it is independent of the solver but not of the author's tooling.
   - Fix: say "a separate implementation by the same assistant (different field construction, line construction and solver)".

5. **F5 (minor) — §9.6 / `lean/BD/Bridge.lean`.** The module docstring promises "bridges to the Mathlib notions they are meant to be", which contradicts §9.6 ("no bridge to a Mathlib structure").
   - `bridge_line_iff` is the tautology `finrank = 2 ↔ finrank = 2`.
   - Fix: correct the docstring, and delete the vacuous lemma or count it honestly.

6. **F6 (minor) — §9.6 and the records.** Several key Lean declarations cannot be audited from the shipped extract.
   - `theorem11_only_if`, `theorem14`, `lemma61` and `equation5` take their essential hypotheses (`IsCLClass`/weights `hc`, `C0Invariant`) as section variables.
   - `records/lean_statements.txt` omits those hypotheses.
   - `Theorem11C0` is paraphrased, not quoted.
   - Layer 8 lists `theorem12_C0`, `theorem12_C0_half`, `lemma61` and `theorem14a_unique` as stmt-invalid, so they are not certified satisfiable.
   - Fix: include `records/lean_statements_full.txt` (the `#check @` output) in the review package, and print `Theorem11C0` verbatim in §9.6.

7. **F7 (minor) — STATEMENT_SHEET.md header.** "the Lean core proves … Lemmas 4.1, 4.2 (in part), 5.1–5.4, 6.1–6.3" overstates the coverage of Lemma 6.2.
   - Lean proves only the non-vanishing consequence, and from `Weil3`.
   - Fix: add "(6.2 in a weaker form)".

8. **F8 (minor) — LAYER13_BLIND.md, final-text reconciliation.** The record still says "the final text is pinned in `records/frozen_revision_r9.txt`", while the other records point to r11.
   - Fix: update the pin.

9. **F9 (minor) — GATE.md.** The signed verdict column still reads C2 `EXISTS-FULL`, superseded only in the concordance.
   - The frozen sheet also cites "[1, Theorems 6.2 and 6.5, Corollary 6.6]" as the source of all of Theorem 1.2.
   - §10 handles this correctly, but a reader of GATE.md alone is misled.
   - Fix: add an inline "(superseded: EXISTS-PARTIAL, see concordance)" in the verdict cell.

10. **F10 (informational) — §9.6.** The non-vacuity of `theorem11C0_of_weil` rests on `WeilBoundSplit L`, which is not established in Lean.
    - My reading: `WeilBoundSplit` as stated is a true theorem, including the d=1 case and constants being excluded.
    - `Weil3` is likewise true (mixed characters, d=3).
    - The gap is formal only, and §9.6 already says so.
    - A kernel-checked instance at q=3 would close it cheaply.

11. **F11 (informational) — battery.** The 7 mutation survivors are correctly classified as true weaker statements.
    - Layer 8 certifies only 48/293; this is disclosed.
    - No action needed beyond F6.

12. **F12 (informational) — front matter / acknowledgements.** The tension between "Final version" and the review status, and the canonical AI paragraph, remain as disclosed under the house rule.
    - The statement that the author hand-checked every numbered statement against its informal counterpart is the only human reading recorded.

**(B) Prose versus code.** Checked:
- the model (points as Z/M, translates of q+1 base lines);
- the per-pattern equation and the total-weight equation;
- `gm_ok` against Gavrilyuk–Metsch;
- the k₀ = max normalisation and the `quad` option;
- the `parts.py` T/Y classification (spread lines classified as Y);
- `relaxed.py` (bounds [−q, 2q], all residues);
- `yspan.py` (a)–(d) and its domains;
- `bd_check.py` (a)–(d), including the sampled `other[::3]`;
- `excl.py` (`droplast` drops a non-normalised vector).

The q+2 normalised count matches 2 BD classes and q complements (e.g. q=29: 2 with value 856, 29 with value 15). The `full.log` gap (q=3, 7, 9) is disclosed. No further issue beyond F1.

**(C) Verification record.** Checked:
- 58 hashes;
- the run_check.sh exit-status caveat;
- machine A/B compare outputs;
- the indep_bd logs for q=3, 5, 7;
- `negctl.log`.

Issues are F2–F4 only.

**(D) Numbers and apparatus.** Checked:
- all 20 numbered items and equations (1)–(5): each label unique, each cross-reference resolves;
- the §7 numbers (12579; 30 q ≤ 101; 13 rank checks; 839/1062 s; 2410 s; 16/24/32 independent solutions) against NUMBERS.md and the logs.

No issue beyond F7–F8.

**(E) Prior art.** The "what is claimed" sentence equals the gate's NONE-FOUND contribution rows. The search counts match SCOUT.md, and the coverage limits are stated. The attribution of Theorem 1.2(a) to [Bcoll, Thm 6.5] is accurate. Only F9.

**(F) Consistency and presentation.** Checked: abstract within limits with no citation; the reference list against the citations; British spelling; no host names in the text; Φ/F disambiguated. No issue beyond F12.

**(G) Limits.** §11 and §9.5 state plainly:
- the uncertified CP-SAT runs;
- the Lean scope and its hypothesis;
- the preprint status of [Bcoll] and [B25];
- that the computations are finite confirmations only.

Only F3 and F4.

**(H) Other defects.** None found.