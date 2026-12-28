**Verdict: minor revision** — I found no mathematical error in any numbered statement or proof for any odd q, but the verification record overstates its own completion in several places, and a few sentences of §7, §8 and §9 are inaccurate or unsupported.

**F1 (major) — title block, §9.1, LAYER13/14/15.** The paper says the check records carry "final-text reconciliation sections", that the blind restatement was "reconciled on the final text", and that "the text is pinned in `records/frozen_revision_r1.txt`". None of this holds for the revision under review:
- `LAYER14.md` ends with two "Final-text reconciliation" headings whose only content is "(To be appended at the final revision…)".
- `LAYER15_CLAIMS.md` has only a conditional sentence there, and its row 2 still quotes "Theorem 1.2 is not new: …", where the paper now says "only partly new".
- `LAYER13_BLIND.md` reconciles round-1 edits only. Its table calls Remark 8.4 "identical", although the remark now carries the point counts and the q = 3 exception; Theorem 1.4 has also gained "(with the defining form … fixed as in §4)".
- The `LAYER14.md` change list (7 items, "Everything else verbatim", "none silent") omits the new O = ∅ argument in Lemma 5.4, the additions to Lemma 4.1, the Cauchy step, the rewritten Remarks 6.4 and 8.4, and the ε→ω rename.
- `LAYER14.md` and `LAYER15_CLAIMS.md` both declare "Text audited: frozen revision r1"; the triage table lists the current text as r3 (`ad7794e6…`), and its round-2 dispositions claim the reconciliations and final pin were done.

This matters because "Final version" and §9.1 assert a completed audit of this text. Fix: write the reconciliations against the current text, complete the change list, re-pin to the current hash, correct the stale quotes, and drop the revision token from the title block.

**F2 (minor) — Remark 8.4.** "for q=3 … the exchanged class is a complement on another quadric" is asserted, but the only support is the coincidence (2q²+q−1)/2 = (q+1)(q+2)/2 = 10; equality of one point count does not identify the class. The opening sentence ("does not force a Bruen–Drudge class or the complement of one") is also false as stated at q = 3 if that assertion is true. Fix: restrict the opening sentence to q > 3, and either cite a source for q = 3 (the classification of x = 5 in PG(3,3), or the paper's own enumeration) or weaken to "for q=3 the count does not distinguish it". All other counts in the remark are correct: I re-derived n_R, n_P and the six comparison values.

**F3 (minor) — Problem 8.2, §7, §9.2, §11.** The q = 7, x = 25 exclusion rests on one uncertified CP-SAT INFEASIBLE (2410 s, machine A only). The shipped run of the same command ended UNKNOWN at 3000 s, and the comparator accepts either status for this log, so "ALL_STAGES_PASS" says nothing about it. The `droplast` control never showed that the solver finds the known feasible point (UNKNOWN after 45 s), although `negctl.py`'s docstring says it "must find a solution". Problem 8.2 nevertheless lists "x=25 by the re-run of §9.2" alongside certified-by-arithmetic exclusions. Fix: in Problem 8.2 write "uncertified, single run; also [B25]"; repeat the run on machine B or state the limitation in §11; correct the `negctl.py` docstring.

**F4 (minor) — §7, enumeration bullet.** "the Bruen–Drudge classes and their complements, q+1 each in q+1 Singer rotations" is wrong. There are 2(q+1) classes of each kind, each family being one orbit under the 2(q+1) rotations of the rays (rotation by q+1 is σ and swaps BD⁺ and BD⁻). The following count (2 + q normalised solutions) is correct and agrees with the logs. Fix: "2(q+1) each, permuted transitively by the 2(q+1) rotations".

**F5 (minor) — §7, identities bullet; STATEMENT_SHEET; NUMBERS.**
- "`structure_check.py` tests its (1) and (2) for every second point" misdescribes the loop. It runs over every point e ≠ 0 as the second point of the line through the fixed point, giving q(q²+q) iterations and q²+q distinct lines.
- `NUMBERS.md` and the program output report "36, 150, … non-spread lines through a point"; these are iteration counts, not line counts.
- `STATEMENT_SHEET.md` lists `structure_check.py` (1)–(2) as a check of eq. (1) and of Lemma 5.1. Those items test tangency types and are unrelated to the residue equation, so eq. (1) has no direct identity test.

Fix: reword §7, and correct the sheet and `NUMBERS.md`.

**F6 (minor) — SUPPLEMENT_ERRATA §6, REPRO §2.**
- Errata §6 cites `sub5_q8_x25_rho5_excl.log`, which is not among the shipped logs listed in the README; round 1 recorded this as fixed.
- Errata §6 says "The re-run used the same per-residue limits; the recorded totals agree". `REPRO.md` and `run_suite.sh` say the re-run used 200/450/300 s per residue against 150 s shipped; the totals differ and are hidden by time normalisation.
- `REPRO.md` gives `sub5_q8_x25.log` both as a 300 s run and as the comparison target of the 3000 s heavy run.
- The `REPRO.md` table gives `census.py 13 1 140 2000 symm` for the order-17 stage; the script runs four `xonly=` commands.

Fix: correct these records. No result is affected.

**F7 (minor) — §9.4.** "the redundant quadratic identity … returns the same solutions": `negctl.py` compares only the solution count on the last output line (5, 7, 9), not the solution sets. Fix: "the same solution counts", as `REPRO.md` says.

**F8 (minor) — Remark 6.4, §9.** "recomputed exactly in ℤ[ζ_{q+1}]" cites `yspan_exact_small.log`, but no program producing that log is named or supplied in the records. Fix: name and deposit the script, or cite only the floating-point values of `yspan.py`. The values 16/32 and 36/48 agree with both logs.

**F9 (minor) — Lemma 4.1 proof; Theorem 1.1 proof.**
- "and Q_d is an elliptic quadric: its zero set Q_d has q²+1 points (see the proof of Theorem 1.4)" is garbled and a forward reference. The fact belongs in §4, where Φ_d is defined: a quadric of PG(3,q) with exactly q²+1 points is elliptic.
- In the proof of Theorem 1.1 the distinctness sentence ("σ fixes each Q′ … so Q is the zero set of c−c∘σ (Theorem 1.4(a)), ε is recovered from …") uses Q, ε and 𝓛 before "Conversely let 𝓛 …" introduces them. Fix: argue directly from the (P3) weights c = ½·1_{Q′} ± (1/2q)·η∘Φ and their complements.

**F10 (minor) — Lemma 3.2 proof.** "The irreducible factors of X^r−1 other than X−1 have degree 4, so A₁ is irreducible" skips a step. Add: A₁ ≠ 1 is semisimple (r ≠ p), its characteristic polynomial has degree 4 and divides a power of X^r−1, so it is a single degree-4 irreducible factor. The conclusion is correct.

**F11 (minor) — notation.** Remaining clashes:
- κ (Lemma 4.2) and κ₀ (§4);
- T (sum in Lemma 6.2), T^± (tangent sets) and T₂ (torus);
- A (sum in Lemma 6.2) and A (direction in Remark 8.1);
- θ (generator character in Lemma 6.2) and θ(⟨s⟩) (sign in Remark 8.1);
- d (direction) and d (number of roots in (P6));
- the Iverson bracket [E] and the ray [z];
- S (Singer cycle), S₀/S₁ and 𝒮(z).

`STATEMENT_SHEET.md` and `LAYER14.md` still write ε for ω in eq. (3), Lemma 4.1 and Lemma 4.2. Fix: rename at least the Remark 8.1 symbols and update the records.

**F12 (minor) — NUMBERS.md.** "`2(q+1)` pairs per (P5)" is wrong: the 2(q+1) pairs γ′ = ±γ belong to Lemma 6.2. Round 2 recorded this as applied.

**F13 (informational) — Remark 8.1.** The sign formula θ(⟨s⟩) = ε_o(−1)^{φ(s)+φ(s_o)}η(−a_o(s)) and the two orthogonality relations are stated without derivation. Nothing depends on them; mark the remark "not proved here". The numbers in it (q < 2000, q ≤ 349, four A at q = 169 and 289) agree with `NUMBERS.md` and the errata.

**F14 (informational) — §9.1, records.**
- "four model families of three vendors": two of the four reviewers are from one vendor family.
- The blind restater of layer 13 (`gemini-4-argon`) is also one of the layer-12 reviewers; state this.
- The supplement README still says "Theorem 1.2 (not new …)" and that `full.log` was "written by an earlier version of the solver". The latter is harmless given the re-run but is not in the errata.
- `SCOUT.md` §2 still says the paper states "Theorem 1.2 is not new".
- The Zenodo record id for [B25] is 25580394 in `SCOUT.md` and 25580393 in the DOI.
- `notes/NOTES.md` dates the first session 27 December and the second 26 December.

**Checked (A) mathematics; no issue beyond F2, F9, F10.**
- Lemma 3.1: sign and q ≡ −1 (mod r) are right.
- Theorem 1.2 (a), (b), the C/C₀ consequences, and the torus of order (q+1)².
- Lemma 3.2: r | q²+1, ord_r(q) = 4, r odd, lift, centraliser, conjugacy.
- Corollary 1.3 (a)–(c). The lists are right: q = 2, 4, 16, 256 give 5, 17, 257, 65537; (q²+1)/2 is prime for q = 3, 5, 9, 11, 19, 25, 29 and composite for 7, 13, 17, 23, 27, 31. The case q = 2 is fine.
- §4 model, eq. (3), Lemma 4.1 (ray counts, q+1 tangents), Lemma 4.2 (κ ≠ 0 via N(s/t) non-square, at most two γ, the element b), eq. (4).
- Lemma 5.1: the four lines cover every ray twice. Lemma 5.2: both identities; the character sum is −η(N(z)), so both values occur for q ≥ 3. Lemma 5.3: the count gives (q−1)/2 lines. Lemma 5.4: both cases.
- Theorem 1.4: all three kinds of lines for (P4); part (b) via (2).
- Lemma 6.1: parity and spread lines.
- Lemma 6.2: A = 2(q+1)q²; T ≤ −2(q+1) + 2q(q+1)(q−1); 𝒮(0) = 0; (A−T)/2 ≥ (q+1)(q²+1−q²+q) = (q+1)². The Weil hypotheses hold (three distinct roots, multiplicities not divisible by q²−1).
- Lemma 6.3: the factor ½ is right. Theorem 1.1: both forms of w_* have the right sums, and both cases follow.
- Edge cases q = 3, 5, 9, 25, characteristic 3 and q ≡ 1 (mod 4) raise nothing.

**Checked (B) prose against code and logs; no issue beyond F4, F5.**
- The model (points as ℤ/M, q+1 base lines), one equation per pattern, the total-weight equation, the Gavrilyuk–Metsch residue filter, k₀ = max, `quad`, the T/Y classification (spread lines are Y; no S pattern), `relaxed.py`, `excl.py`, and the domains of `yspan.py` (b)–(d) all match the text.
- Every §7 number agrees with the shipped logs and `NUMBERS.md`: q+2 for the 13 values q ≤ 31; 4(q+1) for q ≤ 19; no-filter runs for q ≤ 11; T-only for q ≤ 29; relaxed for q ≤ 9; 12579 at q = 5; 30 and 13 prime powers for `yspan.py`; 2(q+1) + 2(q+1) cases in `bd_check.py`; 839 s and 1062 s.
- Group C: `full.log` has 15 entries; the gap at q = 3, 7, 9 is disclosed and the re-run fills it.
- I recomputed the admissible residues {4, 5} for q = 7, x = 25 and the exclusion of x = 15, 20; they are correct.

**Checked (C) verification record; no issue beyond F1, F3, F6, F7, F8.** The 58 hashes, `run_check.sh`, both comparison reports, the independent logs for q = 3, 5, 7 (18, 26, 34 solutions; 26, 62, 114 line orbits), the prime-q restriction, the LP caveat, the control log, the not-re-run list and §9.6 are all consistent with the records.

**Checked (D) inventories; no issue.** There are 20 numbered statements with no duplicates; equations (1)–(5) are each defined once; every section, subsection, (P1)–(P6) and statement reference resolves; no stale numbering survives in the paper itself. The record-side staleness is in F1, F5, F11 and F12.

**Checked (E) prior art; no issue beyond the stale quotes in F1 and F14.** §10 matches the gate with its concordance: Theorem 1.2 is EXISTS-PARTIAL; the "what is new" sentence is a subset of the NONE-FOUND rows; the counts 26/17/66, 86/194/59/78/93/135/476, 33/0/1/3/0 and 18/0 and the seven queries match `SCOUT.md`; the coverage limits are stated. The attribution of Theorem 1.2 is accurate: (a) is [Bcoll, Theorem 6.5] through Lemma 3.1, and (b) overlaps [Bcoll, Theorem 6.2] for prime order, since an odd prime r | q²+1 has ord_r(q) = 4.

**Checked (F), (G); no issue beyond F1, F9, F11.** The abstract is within length, has no citations, and matches the body. Every reference is cited and every citation is listed. Spelling is British. The AI paragraph has its scope sentence. §11 states plainly that the proofs are prose, that there is no Lean formalisation, that the computations are finite and uncertified, and that [Bcoll] and [B25] are unreviewed.