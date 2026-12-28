**Verdict: minor revision** — I found no error in any numbered statement or proof; the remaining defects are in the verification record (one false number, one driver/output mismatch, one over-read solver result, stale records) plus a few small proof and notation points.

**F1 (informational) — §§2–6, 8 (remit A).** Checked line by line, with no error found:
- §3: Lemma 3.1 (0 ≡ x−ρ+qχ with q ≡ −1 mod r); Theorem 1.2(a),(b) and the C/C₀ consequences; the torus (order (q+1)², contains K₀); Lemma 3.2; Corollary 1.3(a)–(c). Both q-lists are correct (5, 17, 257, 65537; 5, 13, 41, 61, 181, 313, 421), and q²+1 is coprime to q³−1 for even q.
- §4: the model (σ = a₀, ν(a₀) = η₀, 2(q+1) rays, eq. (3)); Lemma 4.1 (ray distinctness, polar form, q²+1 points, q+1 tangents); Lemma 4.2 (κ ≠ 0 via N(s/t) a non-square, at most two γ, construction of b); eq. (4).
- §5: Lemma 5.1 (the four lines cover every ray twice); Lemma 5.2 (both identities; norm sum −η(N(z))); Lemma 5.3 (count (q−1)/2); Lemma 5.4 (both cases); eq. (5) on all three kinds of lines; Theorem 1.4(b) and uniqueness.
- §6: Lemma 6.1 (parity of c₃; I checked c₃ = 0 on BD); Lemma 6.2 (A = 2(q+1)q², T ≤ −2(q+1)+2q(q+1)(q−1), (A−T)/2 ≥ (q+1)²); Lemma 6.3 (factor ½, non-vanishing); Theorem 1.1 (both forms of w_*, 2χ_Ext+χ_Tan, distinctness of the 4(q+1) classes).
- §8: Remark 8.1 (the displayed identity and ϑ, which is independent of the ray chosen on ⟨s⟩); Remark 8.4 (n_R, n_P = (2q²+q−1)/2, coincidence with (q+1)(q+2)/2 only at q = 3).
- Edge cases q = 3, 5, 9, 25, characteristic 3 and q = 2 in Corollary 1.3(b): no issue.
- Lemma 3.1 agrees with [Bcoll, Theorem 6.5] as transcribed in the search log, and is proved in full here, so nothing rests on the unreviewed preprint.

**F2 (minor) — (P3).** "each tangent line has its q off-points of one sign, so the q(q²+1) points off Q split equally" omits a step. The count needs every point off Q to lie on the same number of tangents (q+1). Fix: add "each point off Q lies on exactly q+1 tangent lines, all of one sign".

**F3 (minor) — Lemma 5.2 proof; Lemma 6.3.**
- "∑_u η(u²−D)" uses u as a summation variable while u is the weight function throughout §§4–6. The triage records this as "renamed (u)", which created the clash. Fix: use another letter.
- Lemma 6.3 tests "∑_{d∈Y}ψ(d) ≠ 0", whereas the projection onto ψ is ∑ψ̄(d). This is harmless because the character set is closed under conjugation. Fix: say so, or write ψ̄.

**F4 (minor) — §9.1, review timing and independence.** "the reports arrived between 11 s and 6 min after dispatch" contradicts the triage table.
- The Fable reports took 8 min 16 s (r1), 8 min 18 s (r2), 7 min 20 s (r3), 7 min 50 s (r4) and 8 min 56 s (r5). Fix: "between 11 s and 9 min".
- "four automated reviews (different model families)" overstates independence: two of the four are `claude-*` models. Fix: "four models from three families".
- The triage sentences "All four confirmed the proofs of §§3–6 line by line" (round 2) and "all four families after line-by-line checks" (round 1) are not credible for reports returned in 11–42 s. Fix: delete or qualify them.

**F5 (minor) — §9.2, driver versus machine outputs.** Both comparison reports print "field tables: tables 56", but the deposited `run_suite.sh` prebuild list (31 (p,k) pairs including (2,3)) yields 58 distinct tables.
- So the machine outputs were produced by a driver without the q = 8 tables. This is a second undisclosed difference from the deposited driver, besides the disclosed order-17 loop.
- The comparator silently accepts either value (`ptxt not in ('tables 56','tables 58')`).
- Consequence: in the recorded runs the F₂⁶ and F₂¹² tables were built by several concurrent q = 8 jobs, which is exactly the race the prebuild comment says it avoids.
- Fix: disclose this in §9.2 and `REPRO.md`, or re-run with the deposited driver and require 58.

**F6 (minor) — §7, §9.2, §11, Problem 8.2; `REPRO.md`, `GATE.md`, `SCOUT.md`.** The q = 7, x = 25, ρ = 5 INFEASIBLE result is weaker than some records say.
- It is one uncertified run on one machine; the shipped run of the same single-worker command ended UNKNOWN; and the only encoding control had CP-SAT fail to find a planted feasible point in 30 s. The paper text is suitably hedged.
- The records are not. `REPRO.md` §5 says "Every finite result claimed in §7 is reproduced on both machines". The GATE concordance says the re-run "settled" the case. GATE C19 and SCOUT §2 say [B25] "settles" it, while the paper calls [B25] "a separate classification statement".
- The shipped solver version is not recorded, so the UNKNOWN/INFEASIBLE divergence is unexplained.
- Fix: align the records with the paper's wording. Either repeat the run (machine B, or a second seed or solver), or say explicitly that it is unreplicated. State whether [B25] is or is not being used to close the case.

**F7 (minor) — records, stale or inconsistent after r6.**
- Triage "Note on the round-4 text": "frozen as r4 (`records/frozen_revision_r6.txt`)". The r6 row of the triage table is unfilled.
- `LAYER14.md` and `LAYER15_CLAIMS.md` headers say "revisions r1–r4".
- The `LAYER15_CLAIMS.md` final reconciliation and `SCOUT.md` §2 quote "Theorem 1.2 is only partly new …", a sentence no longer in §1.
- GATE C18 and LAYER14 row 22 say "A"; the paper says "B".
- GATE C4, C7, C8 and LAYER14 row 3 still use ε and F for what are now ω and Φ.
- `SUPPLEMENT_ERRATA.md` §20 cites "`REPRO.md` §6", which does not exist (the versions are in §2).
- The `STATEMENT_SHEET.md` §7 row says "middle parameters not settled" without the q = 7 qualification.
- `NUMBERS.md` and `REPRO.md` give different paths for the unpack.
- Title block: the zip hash is said to be in `records/frozen_revision_r1.txt`, a file named for a text revision.
- Fix: one reconciliation pass over the records.

**F8 (minor) — `GATE.md` / §10, the "frozen" sheet.**
- The header says `claims_frozen_at: 02:50Z`; the concordance says "after the 03:10Z freeze".
- The sheet displayed is the amended one (C18 wording, C17 locator), so the artefact called "frozen" and "signed" is not the frozen text.
- `prior_art_started_at` equals `claims_frozen_at`, and the whole search is logged as taking 15 minutes.
- Fix: deposit the 02:50Z sheet verbatim (or its hash) beside the amended one, and use one freeze time.

**F9 (minor) — §9.1, cited inputs.** "[LN, Theorem 5.41] (checked as quoted)" conflicts with LAYER14's coverage limits, which list [LN] among sources "not re-read line by line". (P6) does match the standard statement. Fix: say "quoted; not re-read", or re-read it. Also state that [Bcoll] was read in a workspace copy, not the Zenodo deposit.

**F10 (informational) — §7 and logs (remit B).** Checked: the model, the equation per pattern, the total-weight equation, the modular equality, k₀ = max, `quad`, the T/Y classification, `yspan.py` (a)–(d), `bd_check.py`, `excl.py`, and every §7 number against the logs and `NUMBERS.md`. This includes the 15-entry `full.log` (q = 3, 7, 9 missing, disclosed) and all modular exclusions, which I recomputed by hand (q = 7: x = 15, 20; q = 8: x = 5, 15, 26, 30; q = 13: x = 51, 68; residues {4,5} and {0,1,7,8}). No false sentence found. Residual notes:
- `enum_all_first_run.log` prints the raw status "FEASIBLE", which the current `pgm.solve` never emits. Like `full.log`, it comes from an earlier solver version, and the errata do not say so. The reproduction covers q ≤ 19 with current code.
- §7 says "items (i) and (ii)" of `structure_check.py`; the docstring and §9.5 say (1)–(2).
- The `pgm.solve` docstring says "0 <= k_i <= q" while the code uses k_max = ⌊(q²+q+1−ρ)/(q+1)⌋; the paper is correct.
- The T/Y dichotomy (a line has 0 or 2 singleton directions) is used in the `parts.py` description but checked only for q ≤ 13, and by the independent program for q ≤ 7. This does not affect any proof.

**F11 (informational) — §9.2–§9.6 (remit C).** Checked: 58/58 hashes, `run_check.sh`, the comparator logic against both reports (block and line counts agree), the independent program (complete branching; LP pruning uncertified, as stated; q = 3, 5, 7 logs match), the controls, §9.5 and §9.6. Apart from F4–F6, nothing is overstated.

**F12 (informational) — numbering apparatus (remit D).** Both inventories were built: 20 numbered statements, equations (1)–(5), §§1–11 and §9.1–9.6. Every cross-reference resolves, there are no duplicate numbers, and I found no stale numbering in the paper itself. `namecheck.py`, cited by the statement sheet, was not supplied.

**F13 (informational) — §10 (remit E).**
- The attribution of Theorem 1.2 (part (a) = [Bcoll, Theorem 6.5]; part (b) elementary; Corollary 6.6 for odd q) is accurate. It deliberately departs from the signed EXISTS-FULL verdict, and the concordance documents this.
- The "what is claimed" sentence is a proper subset of the NONE-FOUND rows, with the omissions explained.
- Counts match `SCOUT.md` (26 = 8+16+2; 17 = 16+1).
- Weak points to state plainly: the lemma-level NONE-FOUND verdicts (C7–C15) rest on title and abstract scans; and 14 of the author's 16 same-month Zenodo records were checked by title only, for possible self-overlap.
- "Rodgers, arXiv:2006.16352" is an implausible identifier for the 2013 paper. It was removed from the references but survives in §10. Verify or delete it.

**F14 (informational) — presentation (remit F).**
- The abstract is about 235 words with no citations and is consistent with the body.
- All 19 references are cited, and every citation resolves.
- British spelling is consistent, and there are no host names.
- "Final version, 2026-12-28", "r1" and "r6" are version tokens. The triage says the house checker requires them, which conflicts with the stated rule; this needs an editorial decision, not another round.
- Remaining clashes of notation: T (T^±, T₂, the sum T in Lemma 6.2); N (norm, field size); S (Singer cycle, S₀/S₁, 𝒮); a (spread line, a_d, a₀); d (direction, number of roots); O (set of directions, orbits O_i in §7).

**F15 (informational) — §11 (remit G).** Checked: the paper states plainly that the proofs are prose only, that there is no Lean formalisation, that the computations are finite uncertified confirmations, that the companion preprints are unreviewed, and that no human referee has read it. The acknowledgement sentence "checked each numbered statement … by hand" sits beside the shipped README's "not been checked by an expert"; errata §16 discloses this.