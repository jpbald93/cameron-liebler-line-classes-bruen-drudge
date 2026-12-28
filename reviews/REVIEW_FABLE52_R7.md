**Verdict: minor revision** — I found no error in any numbered statement or proof after a line-by-line check; the remaining defects are in the verification record (script provenance, comparator and control wording, stale record rows) plus a few small proof-presentation points.

**F1 (informational) — (A) Mathematics, §§2–6, 8.** Checked every numbered statement and proof, including (P1)–(P6); no error found.
- Lemma 3.1: sign and q ≡ −1 (mod r) are right.
- Theorem 1.2: (a), (b) and the C/C₀ consequences hold for both parities.
- Lemma 3.2: r is odd, r | q²+1, ord_r(q) = 4, the lift, the centraliser and the conjugacy step are correct.
- Corollary 1.3: (a)–(c) hold. The q-lists were recomputed: the Fermat-prime cases q = 2, 4, 16, 256, and (q²+1)/2 prime exactly for q = 3, 5, 9, 11, 19, 25, 29 among odd prime powers ≤ 29. q = 2 is consistent with the known classes of PG(3,2).
- §4 model and eq. (3): correct, including ω, e, a₀ and the bijections onto S₀ and S₁.
- Lemmas 4.1–4.2: ray counts, nondegeneracy, the q²+1 count, κ ≠ 0, at most two points per direction, and (iii) all check.
- Lemmas 5.1–5.4, eq. (5) and Theorem 1.4: the four-line count, the count over the q−1 lines, both cases of Lemma 5.4 and all three kinds of lines in the Radon step are correct.
- Lemmas 6.1–6.3: A = 2(q+1)q², T ≤ −2(q+1)+2q(q+1)(q−1), and (A−T)/2 ≥ (q+1)² recomputed; the 2-to-1 map γ ↦ ⟨γ⁻¹+γz⟩ and the factor ½ are right.
- Theorem 1.1: both forms of w_* and the distinctness of the 4(q+1) classes check.
- Remark 8.1: the sign ϑ was re-derived and is independent of the ray chosen on ⟨s⟩.
- Remark 8.4: n_R, n_P and the six comparison values are right; the only coincidence is at q = 3.
- Edge cases q = 3, 5, 9, 25, characteristic 3 and q ≡ 1 (mod 4) raise no issue; Lemma 5.4 at q = 3 still has (q+1)/2 > (q−1)/2.
- Lemma 3.1 is proved in the text, so no theorem depends on the unrefereed [Bcoll]. §11 should say so.

**F2 (minor) — Lemma 4.1, proof.** "Since $s/t\notin F$, the elements $s$, $t$ are $F$-independent" is used without a reason inside the proof. The reason (s a square and t a non-square of L, and every element of F a square in L) appears only implicitly, before the lemma. The tangency argument rests on it. Fix: insert "s/t = −(l/l′)²/e is a non-square of L, hence not in F".

**F3 (minor) — (P3).** "the sign is a nontrivial quadratic character on the tangent directions" is not accurate: the tangent directions at P form a PG(1,q), not a group. The fact needed is that Φ induces an anisotropic binary form on T_P/⟨P⟩, whose values are square at (q+1)/2 points and non-square at (q+1)/2. Fix: state that.

**F4 (minor) — (F) Notation.** These clashes remain; rename locally.
- "d" is a direction throughout §§4–5 but a field element in "$y^2-D=d^2$" (Lemma 5.2 proof) and a root count in (P6).
- "T" is the sum in Lemma 6.2, the sets $T^\pm(Q)$, the torus $T_2$ and the pattern type `T`.
- κ (Lemma 4.2) versus κ₀ (§4).
- η₀ is a field element next to the character η.
- In the proof of Theorem 1.4, "so it is an elliptic quadric [Eb85]" repeats what Lemma 4.1 already proves directly; cite the lemma instead.

**F5 (minor) — (C) §9.2, `REPRO.md` §2, `run_suite.sh`.** The deposited driver is not the script that produced the compared outputs.
- Its prebuild list has 31 (p,k) pairs, which gives 58 distinct tables. Both `machine_a_compare.txt` and `machine_b_compare.txt` print "field tables: tables 56", which corresponds to the list without (2,3). The comparator accepts either value (`('tables 56', 'tables 58')`).
- The triage (round 3 F26, round 4 F33) records the q = 8 prebuild entry and the error-token completion marker as added after the runs. The order-17 stage is already disclosed as differing.
- So "The commands and limits below are those actually run" (`REPRO.md`) and the §9.2 description of the driver hold only approximately.
- Fix: deposit the driver and comparator versions as run, with hashes, next to the current ones and say which produced each output directory; or re-run with the deposited script and require `tables 58`.

**F6 (minor) — (C) §9.2 comparator wording.** Three points overstate what `compare_logs.py` does.
- "the comparator's clean-status check (no error token in any log)" contradicts the same paragraph ("the per-$q$ files … the compiler logs and the local quick-check log are not opened"). The code also applies no token check to `10_fullC.log` or `12_spanning.log`.
- The `MODEL_INVALID`/`UNEXPECTED` tokens can never appear in a `census.py` or `parts.py` log: `pgm.solve` initialises `status = "INFEASIBLE"` and overwrites it only for UNKNOWN, FEASIBLE and OPTIMAL. Any other solver status would therefore print as INFEASIBLE. This is recorded in `SUPPLEMENT_ERRATA.md` §14 but not in the paper.
- Every INFEASIBLE line produced through `census.py` inherits this: group C for q ≤ 49, and x = 17, 34 (q = 13), x = 5, 10 (q = 7), x = 13 and x = 10 (q = 8).
- Fix: reword to "no error token in the stage logs it opens"; add the status-mapping limitation to §9.5 and §11; ideally re-run the INFEASIBLE cases through a wrapper that prints the raw solver status.

**F7 (minor) — (C) §9.4 and §7, exclusion control and the q = 7, x = 25 result.** The control and the result are weaker than a reader will infer.
- The witness is checked against constraints re-coded in `negctl.py`, not against the CP-SAT model object. The solver run on that known-feasible model returns UNKNOWN in 30 s. So the control never shows the solver accepting a feasible point of the exclusion encoding.
- The single INFEASIBLE (2410 s, machine A) contradicts in outcome the shipped UNKNOWN (3000 s) of the same one-worker command. It was not repeated on machine B, and the shipped run's solver version is not recorded.
- Fix: add a control that fixes k to the witness and solves, which must return FEASIBLE at once; repeat the 2410 s run on machine B; state the hardware or version difference that explains UNKNOWN versus INFEASIBLE.
- Align the records with the paper's "uncertified" wording: the `GATE.md` concordance ("the re-run settled") and the `LAYER14.md` reconciliation row 23–24 ("settled").

**F8 (minor) — (D) Statement sheet and audit rows.** Several rows are stale or disagree.
- `STATEMENT_SHEET.md` row (4) cites `identities.py` (T2); `LAYER14.md` row 4 cites (M) and `bd_check.py` (d). (T2) is the Lemma 5.2 identity.
- The sheet's Lemma 5.2 row and `LAYER14.md` row 15 cite "(T2)–(T4)". By the program's docstring and §7, (T3) is the difference identity of Remark 8.1 and (T4) the (P5) sum, so only (T2) tests Lemma 5.2.
- The sheet's §7 row still says "middle parameters not settled", without the q = 7 uncertified INFEASIBLE.
- `LAYER14.md` rows 3, 12 and 22 still use ε for ω and "A" for "B".
- `REVIEW_TRIAGE.md`: "the title block pinning r4"; round-1 Opus F12 points to `frozen_revision_r6.txt`; the r7 row reads "(filled on dispatch)".
- Fix: reconcile these with the r7 text.

**F9 (minor) — (C)/(F) Title line and §9.1.** The text is called "Final version … with the verification record applied" and §9.1 says it "was reviewed by four automated reviews … on frozen revisions". The r7 changes have no review round in the record: the (P3) double count, the Lemma 4.1 independence sentence, the Lemma 3.2 product-of-factors clause and the §9 rewording. Fix: say in §9.1 that rounds covered r1–r6 and list the r7 edits as not yet reviewed at pinning.

**F10 (informational) — (C) Review timeline.** r5 was frozen 2 min 45 s after the last r4 report (04:46:55 → 04:49:40), with about 75 findings marked applied, including comparator and driver changes. Combined with the 11-second reports already disclosed in §9.1, the triage should say which dispositions were prepared before all reports arrived and whether the comparison reports were regenerated after each comparator change.

**F11 (informational) — (E) Gate and novelty.**
- §10 is correctly scoped against the gate as amended. Theorem 1.2 is treated as `EXISTS-PARTIAL` (part (a) [Bcoll, Theorem 6.5], part (b) the elementary orbit argument), which matches the Theorem 6.2 / 6.5 / Corollary 6.6 statements quoted in `SCOUT.md` §2. I could not check [Bcoll] itself.
- The "what is claimed" sentence is a proper subset of the `NONE-FOUND` rows: it omits C6, C18, C19 and C21, as `LAYER15_CLAIMS.md` explains. The gate's Decision paragraph still lists Lemma 3.2 among "the paper's claims"; align it.
- The "frozen" claim sheet was amended after the freeze (C18 wording, C17 locator), and the signed C17 verdict cites a reproduction that had not finished at signing. Both are disclosed in the concordance. Keep the original sheet with its hash beside the amended one.
- Search counts in §10 agree with `SCOUT.md` (26, 17, 66, 33/0/1/3/0, 18, seven web queries), and the coverage limits are stated.

**F12 (informational) — (F) Front matter and AI paragraph.**
- The remit's house rule is "no version token", yet the title carries "Final version" and r1/r7 pins. §9.1 records this as required by the format checker; the two rules conflict and the series editor should resolve it.
- "checked each numbered statement against its informal counterpart by hand" and "used to write the Lean proofs" have no referent in a paper with no formal statements. The scope sentences mitigate this but the paragraph still reads as contradictory.
- The supplement README says the proofs "have been read only by their (AI) author" and that nothing was "checked by an expert" (`SUPPLEMENT_ERRATA.md` §16). §11 should repeat that the only human reading is the author's own.

**F13 (informational) — (B) Prose versus code.** Checked §7 against the programs and logs; all sentences are supported.
- Model and solver: Z/M model, q+1 base lines, one equation per pattern, total-weight equation, Gavrilyuk–Metsch filter, k₀ = max, `quad`.
- Counts: q+2 normalised solutions for q ≤ 31; 4(q+1) for q ≤ 19; no modular filter for q ≤ 11; parts T for q ≤ 29 with (q+1)² patterns; relaxed for q ≤ 9; 12579 at q = 5.
- Checks: 30 odd prime powers ≤ 101 with rank for 13 of them; `bd_check.py` 2(q+1) : 2(q+1); group C with 15 shipped entries plus q = 3, 7, 9 disclosed.
- Subgroups: modular exclusions recomputed for x = 51, 68 (q = 13), x = 15, 20 (q = 7), x = 5 and x = 26 (q = 8); residues {4,5} (q = 7) and {0,1,7,8} (q = 13) recomputed.
- Small points: `parts.py` `kind()` labels every pattern that is neither S nor T as `Y`, so "patterns with no singleton direction" is an empirical fact. The O-count in `indep_bd.py` confirms it for q = 3, 5, 7 and `structure_check.py` for lines through one point at q ≤ 13. Say so, or prove the 0-or-2 tangency dichotomy.

**F14 (informational) — (C) Independent re-implementation.** §9.3 describes it accurately: prime q only, q = 3, 5, 7, numerical LP pruning, identification of the classes external. It also independently confirms that x ∈ {0, (q²+1)/2, q²+1} for C₀, which could be said. The docstring of `indep_bd.py` has "LRP branching" and announces "S/T/Y" although the code has a fourth type `O`.

**F15 (informational) — (D) Apparatus and numbers.**
- Inventory: Theorems 1.1, 1.2, 1.4; Corollary 1.3; Lemmas 3.1, 3.2, 4.1, 4.2, 5.1–5.4, 6.1–6.3; Remarks 6.4, 8.1, 8.4; Problems 8.2, 8.3; equations (1)–(5); sections 1–11 and 9.1–9.6. No duplicate numbers, and every cross-reference in the paper resolves.
- Numbers checked against `NUMBERS.md` and the logs: 839 s / 1062 s ("14 and 18 minutes"), pattern counts, 184 + 139 = 323 and 80 odd prime powers for the superseded logs, 36/150/392/810/1452/2366 iterations, Remark 6.4 (16/32, 36/48).
- No discrepancy beyond F5 and F8.

**F16 (informational) — (F)/(G).** Checked: the abstract is within length, has no citations and is consistent with the body. All 19 references are cited. Spelling is British. No host names appear. §11 states plainly what is proved, that there is no Lean formalisation, that the computations are finite and uncertified, and that [Bcoll] and [B25] are not peer reviewed. No issue beyond F6, F7 and F12.