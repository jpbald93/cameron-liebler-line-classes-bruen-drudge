**Verdict: minor revision** — I found no error in any numbered statement or proof, but the Lean record overstates in two places, the verification record is stale or incomplete in several others, and a few sentences of §7 and (P3) need correcting.

**F1 (informational) — §§2–6, 8 (A).** Checked line by line, no issue:
- (P1)–(P6) and equations (1)–(5), including the derivations of (1), (2) and the weight sum.
- Lemma 3.1 (sign and q ≡ −1 mod r) and Theorem 1.2 (a), (b) with the C/C₀ consequences for both parities.
- Lemma 3.2 (r | q²+1, lift of order r, λ = 1, quartic characteristic polynomial, centraliser, conjugacy).
- Corollary 1.3 (a)–(c). The lists hold: 5, 17, 257, 65537 for q = 2, 4, 16, 256; and 5, 13, 41, 61, 181, 313, 421 for q = 3, 5, 9, 11, 19, 25, 29, with 7, 13, 17, 23, 27 correctly absent.
- §4 model, Lemma 4.1 (ray counts, nondegeneracy, q²+1 points, tangent exhaustion) and Lemma 4.2 (κ ≠ 0 via N(s/t) ≠ 1, at most two γ, the choice of b).
- Lemmas 5.1–5.4 and the proof of Theorem 1.4, including all three kinds of lines in the Radon step.
- Lemma 6.1 parity. Lemma 6.2: A = 2(q+1)(q²−1) + 2(q+1) = 2(q+1)q²; T ≤ −2(q+1) + 2q(q+1)(q−1); (A−T)/2 ≥ (q+1)². Lemma 6.3 (factor ½).
- Proof of Theorem 1.1 (both cases of w_*, distinctness of the 4(q+1) classes).
- Remark 8.1's displayed identity and both cancellation cases. Remark 8.4's counts, with the q = 3 coincidence (2q²+q−1)/2 = (q+1)(q+2)/2.
- Edge cases q = 3, 5, 9, 25, characteristic 3, and q = 2 in Corollary 1.3(b).

**F2 (minor) — (P3).** "a similarity of Q with non-square multiplier … exchanges … the two point sets η∘Φ = ±1, so |T⁺| = |T⁻|; every point off Q lies on exactly q+1 tangents …, and double counting gives N₊ = N₋". The similarity already exchanges the two point sets, so N₊ = N₋ is immediate and the double count is superfluous. The existence of such a similarity for an arbitrary elliptic quadric is asserted, not proved; only σ for Q_d is exhibited. Fix: state "σ (or its conjugate) exchanges the two point sets, hence Σ η(Φ(P)) = 0", and delete the double count. `LAYER14.md` still describes the superseded tangent-count justification.

**F3 (minor) — §7, "Other subgroups".** "only the nontrivial candidate x = (q²+1)/2 allowed by the spread-orbit divisibility of Theorem 1.2(b) is searched". Theorem 1.2(b) does not apply to C, since gcd(|C|, q+1) = 2. The divisibility used by `census.py` is `step = (q²+1)/gcd(N, q²+1)`, i.e. C has two orbits of length (q²+1)/2 on Σ. Fix: cite that orbit count (the `census.py` docstring), not 1.2(b).

**F4 (minor) — §7, enumeration bullet.** "the 2(q+1) rotations are pairwise distinct: S/C₀ acts regularly on the 2(q+1) rays, so a non-identity rotation moves every ray". Moving every ray does not imply that the value vector changes. Fix: argue from the vector. The maximum of a Bruen–Drudge vector sits on exactly the two rays of Q, and the rotation by q+1 (σ) swaps the two off-Q values; similarly for the complements. Alternatively cite the distinctness proved in §6.

**F5 (minor) — §9.6, non-vacuity.** "`NonVacuity.bd_PG33` is a kernel-checked witness that a C₀-invariant class with parameter 5 exists at q = 3". The printed statement asserts only `IsCLClass (bdSet (phiA e a) 1)` and `∑ bdWeight = 5`; it contains no `C0Invariant` clause and no "contains a line / misses a line" clause. Fix: say what it states, or strengthen the witness to the full hypothesis list of `Theorem11C0`.

**F6 (minor) — §9.6, the assumed hypothesis.** "The two statements assumed are, verbatim from the Lean source:" is followed by three items in prose paraphrase, and one of them (`Theorem11C0`) is the conclusion, not an assumption. The definition bodies of `WeilBoundSplit`, `Weil3` and `Theorem11C0` are not in the supplied statement records: `lean_statements.txt` has only the theorems, and `Check.lean` only `#check @…`, which prints a type, not a body. The formal result `theorem11C0_of_weil` means exactly what those bodies say, so they are the most trust-critical lines of the core. Fix: print the three `def`s verbatim in §9.6 or in a deposited extract, and correct "two … verbatim".

**F7 (minor) — §9.6, mutation layer.** "729 of 736 conclusion mutations rejected" omits that the battery lists about 33 declarations under "no mutants generated". These include `theorem11C0_of_weil`, `weil3_of_weilBoundSplit`, `bd_isCLClass`, `bd_compl_isCLClass` and `phiA_noLine`; and `def`s are not mutated at all. The headline theorem is therefore untested by this layer. The tamper `weil_drops_hyp` is rejected by "Unknown identifier `hF`", a syntactic breakage that does not show the Weil hypothesis is needed. Fix: disclose both.

**F8 (minor) — §9.6, satisfiability and bridge.** Stated honestly (48/293 certified; no Mathlib bridge), but none of `theorem14`, `theorem11_only_if`, `theorem11C0_of_weil`, `lemma61` (stmt-invalid), `lemma62`, `lemma63` is certified satisfiable. `bridge_line_iff` is the tautology `X ↔ X`, and 36 of the gate's "150 declarations" are aliases. The `Bridge.lean` docstring ("bridges to the Mathlib notions they are meant to be") contradicts §9.6. Fix: correct the docstring and report the gate count as 101 + 13 + 36.

**F9 (minor) — §9.1 / `REVIEW_TRIAGE.md`.** The triage table row r11 reads "(see round 11 section)" three times, and no Round 11 section exists. The text under review (r11) differs from r10 by the changes listed under Round 10, including the rewritten §9.5/§9.6, the (P3) sentence and the abstract. §9.1 says only "The r10 text that added §9.6 was reviewed in round 10". Fix: state that r11 itself was not reviewed, or add the round; remove the placeholders.

**F10 (minor) — records, stale pins and labels.** Triage Round 10 claims all records "point to `records/frozen_revision_r11.txt`", but:
- `LAYER13_BLIND.md` says "the final text is pinned in `records/frozen_revision_r9.txt`".
- The `LAYER14.md` Lean audit names r10 as its object.
- `STATEMENT_SHEET.md` has the heading "Final-text reconciliation (r6)".
- The `LAYER15_CLAIMS.md` header says "revisions r1–r4".
- `LAYER14.md` change-list item 4 places the [E] convention in §6; it is in §2.
- `GATE.md` C18 still says "all A … four A" where the paper says B.

Fix: reconcile.

**F11 (minor) — `GATE.md` / `SCOUT.md`, timing and "no Lean" (C, E).** The gate is labelled "Pre-formalisation gate", with `formalization_started_at: null`, "no `.lean` file exists and none is planned", and framing decision 7 "No Lean core (see PAPER §9.6)". A 7,600-line archive named "v5" was supplied 16 hours later, and the addendum admits "the date the development itself began is not recorded". The pre-formalisation claim is therefore unsupported, and decision 7 contradicts the present §9.6. The "frozen" claim sheet was amended after the freeze (C18 wording, C17 locator); the original is not deposited and no signature is visible on the "signed" record. Fix: drop "pre-formalisation" and "signed", or deposit the hash of the original sheet. The paper's own §10 wording ("frozen before the text was edited") is accurate.

**F12 (minor) — §9.2, driver not as run.** The deposited `run_suite.sh` differs from what produced the machine logs in two places: the prebuild list (logs print `tables 56`, the script gives 58) and the order-17 stage (a loop, not the four `xonly` commands). Both are disclosed, but the script that was actually run is not deposited. "58 distinct pairs (p,k) (the pair (2,3) is additional)" is also imprecise: they are pairs (p,n), and (2,3) adds two tables. Without the q = 8 prebuild, the parallel q = 8 jobs build `exp_2_12.bin` concurrently, which is the race the prebuild exists to avoid. Fix: deposit the as-run script or re-run with the deposited one.

**F13 (minor) — `REPRO.md` §2 against the comparator.** The table column "shipped log(s) compared" lists `sub17_q13_x85_rho0.log`, `…rho8_excl.log`, `sub5_q7_x25_rho5_excl.log` and `sub5_q8_x25.log` for the heavy stage. `compare_logs.py` does not open these shipped files; it checks one status string in the reproduced log. For q = 7 the required string (INFEASIBLE) was set after the fact and differs from the shipped outcome (UNKNOWN). The paper's §9.2 wording is correct; `REPRO.md` is not. "Every finite result claimed in §7 is reproduced on both machines" also needs "except the heavy runs". Fix: correct `REPRO.md`.

**F14 (minor) — §7, §8.2, §9.2, §11: q = 7, x = 25.** The caveats are present and consistent. It should still be said in one place that the claim rests on a single uncertified run on one machine, that the shipped run of the same command ended UNKNOWN, and that the only solver-side control of the encoding returned UNKNOWN (the witness is checked algebraically only). "The first case not covered by … the searches of §7 is q = 13" in Problem 8.2 therefore depends on that run or on the unrefereed [B25]. `SCOUT.md` §2 and GATE C19 say [B25] "settles" the case, while the paper says "separate classification statement". Fix: align the records with the paper; a certificate or second machine would be preferable.

**F15 (minor) — §9.3.** "It shares the algebraic model … with the paper's proofs, which is what it is meant to check". A check that shares the model cannot test the model; it tests the enumeration given the model. It shares the Singer Z/M description with the shipped code as well, not only with the proofs. Fix: reword. The rest of §9.3 matches `indep_bd.py` and its logs (prime q only; 18/26/34 solutions; 26/62/114 line orbits; 22/50/90 patterns; branching complete up to LP numerics; no identification of classes).

**F16 (minor) — §9.1, blind restatement.** "one reviewing family also produced the blind restatement": the prose restatement was written by one family and the Lean stage 6 by another, so two reviewing families are involved. The stage-6 prompt file is named `…_argon.txt` although the writer is the other model. §9.1 does not say that the stage-6 file "was not type-checked" and was compared "by inspection by the same agent"; both are stated in `LAYER13_BLIND.md`. Fix: state these in §9.1.

**F17 (minor) — house rule, host name (F).** `records/lean_battery/summary.md` is headed "Lean statement audit (jack)". Round 10 says host names were scrubbed; `bruen_lean_report.md` reads "(machine A)". Fix: scrub.

**F18 (minor) — GATE addendum against §9.6.** The addendum says the archive has "26 modules `BD/*.lean`". §9.6 says "27 modules" plus `Bridge.lean`; `Bridge.lean` imports 27 and the linter reports 28 files. Fix: correct the addendum.

**F19 (minor) — authorship statements (F, G).** Three records disagree:
- The acknowledgements say the author "checked each numbered statement against its informal counterpart by hand".
- `LAYER14.md` says "the statements and proofs are the author's".
- The shipped README says "The proofs … have been read only by their (AI) author".

`SUPPLEMENT_ERRATA.md` §16 cites the AI statement itself as the record of the hand check, which is circular. Fix: record the hand check with a date and scope, or soften.

**F20 (informational) — §7 against code and logs (B).** Checked, no further issue:
- Model: Z/M, q+1 base lines, one equation per pattern, total-weight equation, the [GM14] filter `comb(x,2) + n(n−x) ≡ 0 mod q+1`, k₀ = max, `quad`.
- Counts: q+2 for the 13 odd prime powers q ≤ 31; 4(q+1) for q ≤ 19; `nomod` q ≤ 11; parts T (q+1)² patterns, q ≤ 29; relaxed q ≤ 9 with bounds [−q, 2q]; 12579 at q = 5.
- Timings: 839 s ≈ 14 min and 1062 s ≈ 18 min.
- `yspan.py`: 30 values of q; rank for 13; PASS excludes the rank; η_L correction −(q+1)².
- `bd_check.py`: 2(q+1) of each case; (d) on the sample `other[::3]`.
- `structure_check.py`: q(q²+q) iterations.
- `full.log`: 15 entries, with q = 3, 7, 9 missing and disclosed.
- Subgroup logs. I recomputed the modular exclusions for q = 7 (x = 15, 20; residues {4,5} at x = 25) and q = 13 (x = 51, 68; residues {0,1,7,8} at x = 85).
- The `pgm.solve` status limitation is disclosed.
- Trivial: §7 calls the `structure_check.py` items "(i) and (ii)"; §9.5 and the errata call them "(1)–(2)".

**F21 (informational) — (D).** Inventory: 20 numbered statements, equations (1)–(5), sections 1–11 and 9.1–9.6. No duplicates; every in-paper cross-reference resolves. Numbers agree with `NUMBERS.md` and `REPRO.md` (58/59/66; 14.5 s; 650/737 and 324/513 s; 16/36 against 65/403; 570 rows; 90/64/26/114; 16/32 and 36/48; 323 = 184 + 139; 80 entries ≤ 349). The Lean counts also agree: `Check.lean` has 101 `#print axioms`; `Bridge.lean` has 13 + 36 = 49; the gate has 150. The two unclosed table rows, (1) and (2), in `STATEMENT_SHEET.md` are a formatting defect only.

**F22 (informational) — (E).** §10 matches `SCOUT.md` (26, 17, 66, 86/194/59/78/93/135/476; arXiv 33/0/1/3/0; GitHub 18; seven web queries; Mathlib `b7808c32`). The "what is claimed" sentence is a proper subset of the NONE-FOUND rows, not exactly those rows: C6, C18, C19 and C21 are omitted, with the reason given. Theorem 1.2 follows the concordance (EXISTS-PARTIAL), not the signed EXISTS-FULL verdict; this is disclosed, and the attribution of (a) to [Bcoll, Theorem 6.5] with (b) proved in §3 is accurate. Lemma 3.1 is proved in full, so nothing depends on the unrefereed [Bcoll]. Coverage limits are stated: [BD99] full text, [Dr98] and Rodgers' thesis unread; MathSciNet and zbMATH not queried. Since [BD99] was not read, the identification of the paper's BD^±(Q) with the classes of [BD99] rests on the survey.

**F23 (informational) — (F).** Abstract is about 270 words with no citation. All 19 references are cited and all citations resolve; bibliographic data are plausible. British spelling is consistent, and Φ versus F is resolved. The "Final version" line conflicts with the no-version-token rule and is retained under the stated house rule. §9 is longer than §§3–6 together; the single-paragraph §9.1 and §9.2 are hard to audit and should be itemised.

**F24 (informational) — (G).** §11 and §9.5 state plainly what is and is not proved, formalised, certified or peer reviewed; subject to F5–F8, there is no further gap between claims and evidence. Reports arriving 11 s after dispatch are disclosed as being of "limited depth".