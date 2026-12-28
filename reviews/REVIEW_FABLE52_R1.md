**Verdict: minor revision** — I found no error in the proofs of Theorems 1.1, 1.2, 1.4, Corollary 1.3 or the lemmas after a line-by-line check, but §7 misdescribes one program, several §9 claims are not supported by the supplied records, and there are scoping and apparatus defects.

**F1 (informational) — (A) Mathematics, §§2–6, 8.** Checked and found correct as stated:
- (P1)–(P6), including Σc = x, the derivation of (1), and both identities of (2).
- Lemma 3.1: sign and q ≡ −1 (mod r) are right; the [Bcoll] parenthetical is indeed vacuous.
- Theorem 1.2(a),(b) and the C/C₀ consequences (gcd, semiregular action on Σ).
- Lemma 3.2: r | q²+1, ord_r(q) = 4, lift of order r, centraliser F[A₁]*/F*, uniqueness, conjugacy.
- §4 model: ν(F*) = (F*)², σ = a₀, 2(q+1) rays, the bijections a → S₀ and a′ → S₁, and (3).
- Lemma 4.1: the rays [s+μt] are pairwise distinct, and q+1 one-point lines through ⟨l⟩ exhaust the tangents.
- Lemma 4.2: κ ≠ 0 via N(s/t) a non-square; at most two γ; the choice of b.
- Equation (4); Lemma 5.1 (the four lines cover every ray twice); Lemma 5.2 (Σ_μ η(N(v+μz)) = −η(N(z))); Lemma 5.3 (the count (q−1)/2); Lemma 5.4; equation (5).
- Lemma 6.1 (parity c₃, spread lines a and a′).
- Lemma 6.2: A = 2(q+1)q²; T ≤ −2(q+1)+2q(q+1)(q−1); S(0) = 0; (A−T)/2 ≥ (q+1)².
- Lemma 6.3 (the factor ½ and non-vanishing of γ⁻¹+γz for non-square z); the w = w_* step and both cases of Theorem 1.1.
- Remark 8.4 (the q+1 tangents cancel).
- Edge cases q = 3, 5, 9, 25, characteristic 3, and q = 2 in Corollary 1.3(b): no failure.

**F2 (minor) — Corollary 1.3(b).** "q even and q²+1 is prime (q=2,4,16,256)" presents a complete list. These are the q = 2^k with 2^{2k}+1 one of the known Fermat primes; whether further ones exist is open. Part (c) has "…", part (b) does not, and `LAYER14.md` row 8 repeats the closed list. Fix: "(the known cases are q = 2, 4, 16, 256)".

**F3 (minor) — Remark 6.4 versus the proof of Lemma 5.4.** The remark says "The proof of Theorem 1.4 uses only the lines ℓ(s,t) and the equation Σu(r)=q". The printed proof of Lemma 5.4 (case O = ∅) ends with "ℒ is stabilised by … C, and x∈{0,q²+1} by Theorem 1.2", which goes through Lemma 3.1 and equation (1) on the spread lines. The whole of §5 also uses the integers k of (P2). Fix: replace the last step by the direct contradiction. If O = ∅ then k(z) − k(η₀z) = u⁻(z) is odd for every z, so u⁻ = 0 is impossible. Add "and the integrality (P2)" to the remark.

**F4 (major) — §7 "Parts of the system" versus `parts.py`.** The paper says "The lines ℓ(s,t) and the spread lines alone already force the same solutions (q≤29)". In `parts.py`, `kind()` returns `'S'` only when every direction carries exactly one point. A spread line has two points on each of (q+1)/2 directions, so it is classified `'Y'` and the `'S'` branch never fires. `structure_check.py` asserts `ntang == 0` for spread lines, which confirms this. The logs agree: "patterns {'T': 16, 'Y': 6}, used 16". So the T runs used the two-tangent patterns and the total-count equation only, with no spread line. The program docstring ("and spread lines") is wrong in the same way, and `indep_bd.py` copies the same `kind`. The Y sentence ("with the spread lines, leave 12579") is true only because the spread patterns sit inside `'Y'`. Fix: write "the lines ℓ(s,t) alone (with the total-count equation)" and correct the docstring, or add the two spread patterns and rerun.

**F5 (minor) — §7 omissions relative to the code.**
- (i) Every model includes the total-weight equation Σ|O_i|k_i = …, which is not mentioned ("one equation (1) per pattern of a line").
- (ii) The solutions for 13 ≤ q ≤ 31 are identified as Bruen–Drudge only through the count q+2 and the n-distributions; `bd_check.py` identifies them explicitly only for q ≤ 11. Say so.
- (iii) "q+2 normalised solutions" counts solutions with k₀ = max including ties (2 Bruen–Drudge rotations plus q complement rotations), not classes up to the Singer cycle (there are 2). Say so.
- (iv) "the rank q+1 … was computed directly" uses floating-point `numpy.linalg.matrix_rank` on a subset of z (e < 2(q+1)) with rotations. Say "numerically".
- (v) The group-C runs search only x = (q²+1)/2, the single admissible multiple.

**F6 (informational) — §7 numbers against the shipped logs.** All agree:
- normalised enumeration: q+2 for the 13 values q ≤ 31; pattern counts (q+1)² + (q²+3)/2;
- unnormalised: 4(q+1) for q ≤ 19; no modular filter: q ≤ 11;
- parts T: q ≤ 29; relaxed: q ≤ 9; parts Y at q = 5: 12579;
- `yspan`: 30 prime powers, rank for 13 values;
- `bd_check`: 2(q+1) for each case;
- timings 839 s and 1062 s, i.e. 14 and 18 minutes;
- proper subgroups: the lists for orders 17, 5 and 13.

"odd q≤49" for the group C is not supported by the shipped `full.log` (15 entries; q = 3, 7, 9 absent). It rests on the re-run, which §9.2 and the errata disclose. That is acceptable, but §7 should carry a pointer to it.

**F7 (major) — §9.2, two-machine reproduction.** The paper says "Every computation claimed in §7 was then re-run … on both machines" and "every finite result claimed in §7 is reproduced". The supplied records show a comparison verdict for machine B only. `REPRO.md` §2 says "Machine A: see the summary below (`machine_a_compare.txt`)" and gives no summary and no machine-A timings. `LAYER14.md` row 26 says "machine A pending", while its own preamble says "ALL_STAGES_PASS on both machines". `NUMBERS.md` defers to `REPRO.md`. The "(per-machine times in `REPRO.md` §2)" exist for one machine only. Fix: put the machine-A comparison output and timings in `REPRO.md` and remove "pending", or reduce the claim to one machine.

**F8 (minor) — §9.2, `run_suite.sh` does not match the record.**
- (i) `compare_logs.py` compares `sub5_q8.log` with `11_sub5_q8.log` and `11_sub5_q8_excl.log`. The script never creates the latter. The `xonly=` runs skip the "excluded by the modular equality" lines, because the `continue` precedes the print. As shipped, three lines would be MISSING and the stage would FAIL. The "reproduced separately" step is not in the script.
- (ii) Limits are per residue (errata item 6), yet the script uses `450 … xonly=20` and `300 … xonly=25` where the shipped runs used 150 s per residue. The heavy run is `3000 … xonly=25`, where `REPRO.md` says 1500. The shipped q = 31 run used limit 2400 (`NOTES.md`), not 7000. So "re-run with the limits recorded for the claimed runs" and "the same limits" are not accurate. The outcomes are unaffected because times are normalised away.
- (iii) Errata item 6 cites `sub5_q8_x20.log` and `sub5_q8_x25_rho5_excl.log`, which are not in the README file list.

**F9 (minor) — §9.4, exclusion control.** The paper says the dropped class "satisfies every constraint of the exclusion model (verified exactly: all 570 line constraints and the total), so the model with the dropped class is feasible". Three problems:
- The model also contains k₀ ≥ k_i and 15 difference constraints, and the verification list does not cover them.
- The class was "rotated to the normalisation". A non-trivial Singer rotation of a C₀-invariant class is another of the 16 classes with ρ = 5, so it is one of the 15 still excluded. The control is valid only if the dropped class already has k₀ = max, and the record does not show this.
- `negctl.log` shows the solver returned UNKNOWN (45 s) on this instance, whereas the `excl.py` docstring says "one class is then found". The paper omits this.

Fix: verify and log all constraints for the unrotated dropped class, and state the UNKNOWN outcome.

**F10 (minor) — §9.3, independent re-implementation.** `indep_bd.py` takes `fq = list(range(q))` as 𝔽_q inside 𝔽_{p^{4k}}. That is a subfield only for k = 1. For q = 9 the "lines" are not lines, and the assertion `len(lines0) == q*q+q+1` should fail. The explanation in `REPRO.md` §4, "q=9 did not finish within the time budget: the LP branching is exponential", is therefore doubtful. The paper's "last monic irreducible degree-4 polynomial over 𝔽_q" is also accurate only for prime q. Fix: state that the program is valid for prime q only (q = 3, 5, 7 are unaffected), and correct the q = 9 note. The coverage statement (q = 3, 5, 7; shared algebraic model; LP feasibility in floating point with exact check of accepted solutions) is otherwise fair.

**F11 (minor) — §9.1 and the statement sheet claim checks that do not exist.**
- (i) `STATEMENT_SHEET.md` row (1) and `LAYER14.md` row 1 say `structure_check.py` "verifies n_P ≡ ρ for the BD class". The program checks only its items (1) and (2); item (3) appears in the docstring and is not implemented.
- (ii) §9.1 says the records carry "final-text reconciliation sections". In `LAYER14.md` and `LAYER15_CLAIMS.md` these are conditional placeholders ("If the review rounds change …"), and `REVIEW_TRIAGE.md` is not among the supplied records.
- (iii) `LAYER13_BLIND.md` says r1 used F for the form and that the final text differs from r1. `LAYER14.md` audits "r1" as already containing Φ. The paper header pins "the text" to `frozen_revision_r1.txt`. It is unclear which text is frozen. Fix all three.

**F12 (minor) — §10 and the gate, Theorem 1.2 attribution.** "Theorem 1.2 ([Bcoll, Theorems 6.2 and 6.5, Corollary 6.6])" and "it is quoted here" overstate. By `SCOUT.md` §2, [Bcoll] contains Theorem 6.5 (which is Lemma 3.1), Theorem 6.2 (prime r with ord_r(q) = 4 gives r | x) and Corollary 6.6 (involution). The statement for arbitrary H ≤ S, in particular "|H| divides x", is not a [Bcoll] statement. The printed proof uses only Theorem 6.5 and the orbit argument; Theorem 6.2 and Corollary 6.6 are not used. Fix: write "a consequence of [Bcoll, Theorem 6.5] and an elementary orbit argument; cf. Theorem 6.2, Corollary 6.6", and replace "quoted" by "derived". The gate's EXISTS-FULL for C2 should be EXISTS-PARTIAL or carry this note.

**F13 (minor) — §1 "what is new" versus the gate.** The sentence names C1, C4, C7–C17. It is a subset of the NONE-FOUND rows, not "exactly" those rows as `LAYER15_CLAIMS.md` asserts: C6, C18, C19 and C21 are also NONE-FOUND. The gate's decision paragraph and `SCOUT.md` §5 list Lemma 3.2 among claims the paper "may claim as new", while the paper disclaims it. Gate framing decision 2 omits Remark 6.4, which the paper includes. The flat "What is new in this paper is …" also conflicts with §10 "which is not a claim that they are new". Fix: write "What is claimed here (not found in the sources of §10) is …", and align the wording of `LAYER15_CLAIMS.md` and the gate.

**F14 (minor) — §10 search record.**
- (i) "General web search (eight queries)": `SCOUT.md` §0.9 lists seven.
- (ii) "no record with 'Bruen-Drudge' in the title except the author's [B25]": the title of [B25] in the reference list does not contain "Bruen–Drudge".
- (iii) The "characterization" query (476 hits) is omitted from §10.
- (iv) `GATE.md` is stamped frozen 02:50Z and finished 03:05Z, "before the reproduction runs". Yet its verdict rows C16, C17 and framing decision 5 cite reproduction results (two-machine re-run, q = 3, 7, 9 INFEASIBLE). Either the gate was edited after signing or the timestamps are wrong; state which.
- (v) `SCOUT.md` §0.5 contains a drafting residue ("includes the author's two arXiv entries? no —").

The coverage limits (MathSciNet and zbMATH not queried; [BD99], [Dr98] and Rodgers' thesis unread) are stated plainly.

**F15 (minor) — Remark 8.1.** "verified … for all odd prime powers q<2000 (for q≤349 for all A; exactly four A seem to fail for q=169 and for q=289)" reads as self-contradictory. The intended meaning is that some A works for every q < 2000, that all A were tested for q ≤ 349, and that four A are rank-deficient at 169 and at 289. "exact computation" should say that the rank was computed modulo primes: full rank modulo p is rigorous, while deficiency modulo three primes is only indicative, hence "seem". Errata item 7 says "A′ ↔ q−A′"; the logs (30↔140, 50↔120 at q = 169) show q+1−A′.

**F16 (minor) — (D) apparatus.** Inventory: 20 numbered statements (Theorems 1.1, 1.2, 1.4; Corollary 1.3; Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3; Remarks 6.4, 8.1, 8.4; Problems 8.2, 8.3). Equations (1)–(5), §§1–11 and §§9.1–9.6. There are no duplicate numbers and every in-paper cross-reference resolves. Stale or wrong items outside the paper text:
- `bd_check.py` docstring: "[Theorem 1.2(a), eq. (5)]" should be Theorem 1.4(a); "(c) … [proof of Theorem 1.4]" should be the proof of Theorem 1.1.
- The supplement README and gate rows C21 and framing 6 call the search record "Section 9"; in the paper it is §10.
- `NUMBERS.md`: "9 entries: 3,…,31 — 13 q"; "`2(q+1)` pairs per (P5)"; "(star 0 s, 10 s)".
- `REPRO.md` §2: "the q=25 line of the order-5 subgroup" should be x = 25.
- `LAYER14.md` row 26: "readings: q=3:16? —".
- The constants c₀ and c₃ have no c₁, c₂ between them.

**F17 (minor) — (F) presentation.**
- (i) The abstract contains the section reference "(§10)", although `LAYER14.md` change 1 says the abstract has "no section reference". It has no citation and about 200 words, which is fine.
- (ii) Version tokens: the header "Final version, 2026-12-28", and "frozen_revision_r1" in the header and §9.
- (iii) Notational clashes: Q is the quadric and also the field size in (P6); `\varepsilon` (sign) and `\epsilon` (element of K); κ in Lemma 4.2 and κ₀ in §4; η₀ (field element) and η (character); S, S₀/S₁ and 𝒮(z).
- (iv) §9.5 "The complements, proofs and other mathematical content" is garbled.
- (v) "torus of order (q+1)² fixing two skew lines" (§1) is asserted without specifying the group; either define it or drop it.

Checked: all 19 references are cited and every citation key resolves; British spelling; no host names in the paper; the AI paragraph and scope sentence are present.

**F18 (informational) — (G) limits.** §11 and §9.5–9.6 state plainly that there is no Lean formalisation, that the computations are finite confirmations, that CP-SAT gives no certificates, that the companion preprints are unreviewed, and that no human referee has read the paper. One tension remains. The acknowledgements say the author "checked each numbered statement against its informal counterpart by hand"; that phrase is meaningless without a formal counterpart. The supplement README says the proofs "have been read only by their (AI) author". Reconcile, and state exactly what the human check covered.