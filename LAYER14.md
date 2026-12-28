# LAYER14 — restatement audit (statement by statement, against the source)

Text audited: `PAPER.md` (revisions r1–r4; the final text hash is in `records/frozen_revision_r12.txt`; the reconciliation is at the end of this file), the
house format of the author's manuscript of 27 December 2026 with the verification record
applied. Sources read: the author's manuscript (`paper/singer.tex` of the supplement, sha256
`0ad6cc31…`, identical in content to the published PDF Draft v2 of 27 December 2026), the
author's supplement (`code/`, `logs/`, `notes/NOTES.md`, `superseded/`), the full text of the
cited companion papers in the workspace (`AFM/PaperCLPG3Q/PAPER.md`, §6 and Theorem 1.3;
`AFM/PaperPG37X25/PAPER.md`, Abstract, §1), the Ihringer survey (arXiv:2411.16288v2, §5.1–§5.2),
and the deposited check records (`REPRO.md`, `NUMBERS.md`, `records/repro/`). Recompute, not
trust: every number below was recomputed on the re-run logs (`REPRO.md` §2; `compare_logs.py`
ALL_STAGES_PASS on both machines), the independent re-implementation (`REPRO.md` §4), and by
hand arithmetic where stated.

Method: for each numbered statement, **S** = what the source establishes (from the source
side: the printed proof, the cited paper, the deposited computation); **C** = comparison with
the printed sentence (identical / narrower / wider / difference).

| # | statement | S (source) | C (comparison) |
|---|---|---|---|
| 1 | eq. (1): Σ_{P∈ℓ} k_P = x − ρ + q χ_L(ℓ) | (P2) [Pe91]: n_P + m_π = x + (q+1)·|{ℓ ∈ L: P ∈ ℓ ⊂ π}|; all n_P ≡ ρ mod q+1; k_P = (n_P − ρ)/(q+1); the sum over ℓ is Σ n_P − (q+1)ρ = (q+1)x + q(q+1)χ − (q+1)ρ = (q+1)(x − ρ + qχ); `structure_check.py` implements only its items (1)–(2), not the residue item (3) of its docstring (see `SUPPLEMENT_ERRATA.md`) | identical (re-derived: Σ_{P∈ℓ} n_P = (q+1)x + q(q+1)χ_L(ℓ)); cited input |
| 2 | eq. (2): the two BD identities | (P3) [BD99]; `identities.py` (B): BD weights q·c give line sums 0 or q, q ≤ 13; `bd_check.py` (d): sampled transversals have u-sum 0 or q, q ≤ 11 | identical; cited input |
| 3 | eq. (3): ν(l+ωl′) = l² − e l′² | proof: (l+ωl′)^{q²} = l − ωl′ (since ω^{q²} = −ω from ω^{q²−1} = −1) and ν = ·^{q²+1}; `identities.py` (M) q ≤ 13 | identical |
| 4 | eq. (4): u(s)+u(t)+2Σ_{μ∈(F*)²}u(s+μt) = qχ(s,t) | proof: Lemma 4.1 (points of ℓ(s,t) on rays [s], [t], [s+μt] twice) and (P1) (c(P) = u(r)/q); `identities.py` (M) and (T2) q ≤ 13; `bd_check.py` (d) | identical |
| 5 | eq. (5): u⁻(z) = ε_o η(a_o(z)) | proof of Theorem 1.4: the u⁻-sum on lines with [s] on o is q ε_o η(a_o(t)), equal to the sums of ε_o η(a_o(·)) by (P5); (P4) Radon inversion; `bd_check.py` (a) q ≤ 11 on all classes | identical |
| 6 | **Theorem 1.1** | prose proof §§4–6: Lemma 3.2 reduces to C0; Theorem 1.2 gives x=(q²+1)/2; Theorem 1.4 and Lemmas 6.1–6.3 give w=w_* and (2) gives L = BD^ε(Q) or its complement; the 4(q+1) classes are distinct and C0-stabilised; computation: `census.py` q ≤ 31 normalised solutions q+2, unnormalised 4(q+1) q ≤ 19; independent re-implementation q=3,5,7 gives 4(q+1) classes at x=(q²+1)/2 | identical to the manuscript; all clauses checked: the "more precisely" clause follows from the first and the count 4(q+1) is reproduced |
| 7 | **Theorem 1.2** | [Bcoll, Theorem 6.5] for (a) via Lemma 3.1; (b) proved in §3 (semiregular action on the spread: S transitive on Σ with kernel K0, so H ∩ K0=1 gives |H| \| |L ∩ Σ| = x); the C/C0 consequences by gcd(q²+1, q+1) ∈ {1,2} | identical; the attribution to [Bcoll, Theorems 6.2 and 6.5, Corollary 6.6] holds for Lemma 3.1 (Thm 6.5), the C-invariant triviality for q odd (Cor 6.6 with the involution σ) and Thm 6.2 (r \| x for ord_r(q)=4, cf. Cor 1.3); the (b) argument is elementary and self-contained |
| 8 | **Corollary 1.3** | (a) Lemma 3.2 + Theorem 1.2; (b) q²+1 prime for q even is a primitive prime divisor of q⁴−1 and (a) applies with x<q²+1 (Cauchy's theorem gives the element of order q²+1); (c) Theorem 1.1 + C0-stabilised BD classes (Cauchy again); q-lists: q = 2,4,16,256 are the known even q=2^k with 2^{2k}+1 Fermat prime (not an exhaustive list; further Fermat primes are open); q = 3,5,9,11,19,25,29 are the odd prime powers q ≤ 29 with (q²+1)/2 prime (q=15 is not a prime power; q=31: 481=13·37) | identical; the q-lists re-derived by hand; (b) reworded to "the known cases" |
| 9 | **Theorem 1.4** | prose proof §5 (Lemmas 5.1–5.4, eq. (5)); Q_o has q²+1 points → elliptic quadric [Eb85]; (b) from (P1)+(2) | identical; the form is renamed Φ; no clause changed |
| 10 | **Lemma 3.1** | [Bcoll, Theorem 6.5] verbatim; proof: sum k over ℓ ∈ Σ′ in orbits of length divisible by r, 0 ≡ x−ρ+qχ mod r, q ≡ −1 mod r | identical; the parenthetical "(q odd if r = 2)" of the source is vacuous for r \| q+1 and is noted in the proof |
| 11 | **Lemma 3.2** | proof §3: r primitive divisor ⇒ r \| q²+1, ord_r(q)=4; lift A1 of order r; centraliser in GL is F[A1]*; centraliser in PGL is a Singer cycle; q odd: r odd divides (q²+1)/2; all Singer cycles conjugate | identical; Zsigmondy [Zs] for existence; elementary |
| 12 | **Lemma 4.1** | proof §4: points l+λωl′ on ray [s+λ²t]; s/t non-square ⇒ s/t ∉ F ⇒ s+λ²t ∉ Fs, t ∉ Fs; q+1 lines through ⟨l⟩; `identities.py` (M) q ≤ 13; `jlines.py` (2) rays q ≤ 17 | identical |
| 13 | **Lemma 4.2** | proof §4: (i) F-linearity and injectivity; (ii) a0α multiplies by η0 and negates γ; κ = βs+β^q t^q ≠ 0 since N(s/t) non-square; γ² = −κ/κ^q at most two; injectivity of α ↦ α^{q−1} on L*/F*; (iii) b∈K* with ν(b)=s/l²; `jlines.py` (1)–(3) q ≤ 17, (4) q ≤ 11 | identical |
| 14 | **Lemma 5.1** | proof §5: (i) (1) mod 2; c0 = x−ρ; (ii) the four lines' ray counts add to 2Σu = 2q; (iii) contradiction with (ii) | identical; `identities.py` (T1) q ≤ 13; `structure_check.py` (1)–(2) q ≤ 13 |
| 15 | **Lemma 5.2** | proof §5: add (4) for (s,t) and (η0s,t); the second identity symmetric; transitivity of F-squares on the lines; norm quadratic polynomial ⇒ η∘N takes both values | identical; `identities.py` (T2)–(T4) q ≤ 13 |
| 16 | **Lemma 5.3** | proof §5: o∈O gives χ(s,t)=χ(η0s,t); line sums qχ − w(o)/2; total over q−1 lines (q−1)/2(q−w(o)); exactly (q−1)/2 lines | identical; `bd_check.py` (b) q ≤ 11 |
| 17 | **Lemma 5.4** | proof §5: two o≠o′ contradict (P5); O=∅ ⇒ u⁻=0 by (P4), but φ(z)≠φ(η₀z) would make u⁻(z)=k(z)−k(η₀z) odd and nonzero | identical to the final text (the direct parity contradiction was adopted in round 1; the earlier wording via C and Theorem 1.2 was removed) |
| 18 | **Lemma 6.1** | proof §6: line of Lemma 4.2(iii) lies two-by-two on both rays of each direction Y; k⁺(d) even iff d=o; χ(ℓ) ≡ (q+1)/2 + [o∈Y] + x − ρ mod 2; c3 = (q+1)/2 + x − ρ mod 2; spread lines a, a′ | identical; `bd_check.py` (c), `jlines.py` (4) q ≤ 11 |
| 19 | **Lemma 6.2** | proof §6: |S(z)|² expansion; pairs γ′=±γ contribute 2(q+1)(q²−1) to A and −2(q+1) to T; γ′²≠γ² via the bijection z ↦ (1+γ²z)/(1+γ′²z): 2(q+1) to A; A = 2(q+1)q²; Weil: inner sum ≤ 2q; T ≤ −2(q+1)+2q(q+1)(q−1); (A−T)/2 ≥ (q+1)(q²+1−q(q−1)) = (q+1)² | identical; arithmetic re-derived: A−T ≥ 2(q+1)(q²+1−q²+q) = 2(q+1)² ✓; `yspan.py` (a)–(c) for 30 odd prime powers q ≤ 101 confirms A and the bound |
| 20 | **Lemma 6.3** | proof §6: span invariant under the regular representation of P(L); trivial character, η_L with Y=P0, other ψ via S(z)/2 ≠ 0 | identical; `yspan.py` (d) rank q+1 for q ≤ 31 |
| 21 | **Remark 6.4** | exact recomputation in Z[ζ_{q+1}] (`records/repro/yspan_exact_small.log`): q=3 min 32, bound 16; q=5 min 48, bound 36; `yspan.py` logs agree (32.0, 48.0) | identical; the paper notes the exact recomputation and the FFT confirmation |
| 22 | **Remark 8.1** | [superseded computation: `superseded/spanning_first_pair.log` (184 q entries, 3..999), `…_2000.log` (139 entries, 1001–1999; 323 odd prime powers in total), `spanning.log` (80 q entries, all pairs q ≤ 349; q=349: 174 pairs), `spanning_details.log` (q=169: A′=30,50,120,140 rank 168; q=289: A′=30,70,220,260 rank 288)]; the q ≤ 61 slice reproduced (SPANNING_MATCH=1) | identical; the final text says four B have rank q−1 modulo the primes tried (deficiency only indicative); the details log has 4 at each of q=169, 289 |
| 23 | **Problem 8.2** | r \| x by Theorem 1.2; q=13, (q²+1)/2=5·17; r=17: only x=85 remains (§7 log sub17_q13: x=17, 34 INFEASIBLE, 51, 68 excluded); [B25] for q=7 | identical |
| 24 | **Problem 8.3** | §7 logs: q=8, order 13: INFEASIBLE (small.log); order 5: x=10 INFEASIBLE, x=5,15,30 excluded, x=20,25 not settled | identical |
| 25 | **Remark 8.4** | [GMP18] derivation; [Ih24, §5.1.2] derived Bruen–Drudge families; the exchange of the q² secants through R (not in its tangent plane π) and the q² externals in π (not through R) changes χ by χ_{line(π)} − χ_{star(R)}, a CL vector; after the exchange n_R=(q+1)/2 and n_P=(2q²+q−1)/2 for P ∈ Q\{R}; the six point-count values of a Bruen–Drudge class and a complement (on and off their quadric) are not this value for q>3, and at q=3 it equals (q+1)(q+2)/2 | identical to the final text (round-1/2 corrections: count n_P fixed; q=3 exception recorded) |
| 26 | §7 computations | shipped logs and re-run logs: identical semantic content (`compare_logs.py`: ALL_STAGES_PASS on machine A and machine B; reports `records/repro/machine_a_compare.txt`, `machine_b_compare.txt`); all numbers in `NUMBERS.md` | identical; see `SUPPLEMENT_ERRATA.md` for the gap (full.log lacks q=3,7,9; re-run adds them INFEASIBLE) and the description corrections (§7) |
| 27 | §9–§11 (verification, prior art, limits) | `REPRO.md`, `NUMBERS.md`, `GATE.md`, `SCOUT.md`, `LAYER15_CLAIMS.md` | accurate against the records; no overclaim found in this audit |
| 28 | §1 preamble / (P1)–(P6) | classical: (P1) weights [CL82; Pe91]; (P2) [Pe91]; (P3) [BD99]; (P4) Radon inversion (standard); (P5) quadratic character sums (standard); (P6) [LN, Theorem 5.41] | identical; cited, not proved |

## Changes from the author's manuscript (all recorded, none silent)

1. Layout: house format (title page, numbered sections, §§9–11 verification / prior art / limits,
   acknowledgements, references with keys); the abstract has no citation and no section
   reference; the author's §9 search record was replaced by the §10 search record of 28 Dec 2026.
2. Notation: the quadratic form is renamed $\Phi$ (and $\Phi_d$) to free $F$ for the field
   (Layer-13 ambiguity 1); no formula changes otherwise.
3. Lemma 3.1: the parenthetical "(q odd if r = 2)" of [Bcoll, Theorem 6.5] is noted vacuous;
   the proof adds "the formula uses q ≡ −1 (mod r)".
4. §6: "Throughout, [E] denotes the indicator of a condition E" added (Iverson bracket).
5. Remark 8.1: "(for chosen representatives s, t ∈ L*; another choice multiplies h_{s,t} by a
   sign)" added.
6. §7: the sentence "The group C gives no solution for odd q ≤ 49" covers q = 3, 7, 9, absent
   from the shipped `logs/full.log`; the re-run adds them (INFEASIBLE), recorded in
   `SUPPLEMENT_ERRATA.md`.
7. Round 2–3 local corrections (also reflected in the reconciliation below): Lemma 5.2's
   last sentence strengthened; Lemma 4.1 proof (pairwise distinct rays; direct ellipticity
   and tangent count; symmetric a′ sentence); Lemma 5.4 O=∅ ending; Lemma 6.2 root
   multiplicities; Lemma 6.3 nonvanishing; Theorem 1.1 distinctness wording; Remark 8.1 sign
   derivation (ϑ, B); Remark 8.4 point counts and odd q>3 restriction; Problem 8.2 wording;
   §9 verification text rewritten.
8. Everything else is verbatim in content: the statements and proofs are the author's.

## Coverage limits of this audit

The cited papers were read in the workspace full-text copies ([Bcoll], [B25]) or in the
survey [Ih24]; [BD99] was read only through the survey's description ([Ih24, §5.1.1]) and its
abstract (paywalled); [GMP18], [GM14], [FMX15], [FMRXZ21], [DDMR16], [Eb85], [Pe91], [CL82],
[Ro13], [LN] were not re-read line by line for this paper (their statements used here are
classical or quoted in the cited companions). The proofs of Theorems 1.1 and 1.4 and of the
lemmas were audited line by line against the manuscript and re-derived by hand (before the round-10 Lean core, whose audit is at the end of this file); no machine
checks the prose beyond the identity tests of §7 (which are not a proof). The computation was
re-derived for all claimed q-ranges (reproduction, both machines) and independently for
q = 3, 5, 7 (`REPRO.md` §4).


## Final-text reconciliation (after the review rounds)

The audit above was made on r1; the text was revised in rounds 1–3 (`REVIEW_TRIAGE.md`) and
the final text is pinned in `records/frozen_revision_r12.txt`. Rows re-audited on the final
text (all statements remain the same mathematics; no hypothesis was changed):

| row | final-text check |
|---|---|
| 1 (eq. (1)) | unchanged; the remark that `structure_check.py` verifies it was removed (the program tests tangency types only) |
| 3–5 (eqs. (3)–(5)) | unchanged; (P3) now also proves in one line that BD^ε(Q) is a CL class with c = ½1_Q + (ε/2q)η∘Φ; the element of K is renamed ω |
| 6 Theorem 1.1 | proof: distinctness argued by σ fixing each Q′ and exchanging T±, Q the zero set of c−c∘σ (Theorem 1.4(a)); no change in statement |
| 7 Theorem 1.2 | heading "(part (a): [Bcoll, Theorem 6.5]; cf. [Bcoll, Theorem 6.2 and Corollary 6.6])"; §1/§10: "Part (a) of Theorem 1.2 is an application of [Bcoll, Theorem 6.5] …; for odd q the consequence for C is [Bcoll, Corollary 6.6] (part (a) with r=2), and for even q it follows from part (b); part (b) is the elementary spread-orbit argument of §3 (for an element of prime order it overlaps [Bcoll, Theorem 6.2])" |
| 8 Corollary 1.3 | (b) "the known cases are q=2,4,16,256"; Cauchy's theorem added in (b),(c) |
| 9 Theorem 1.4 | defining form fixed ("with the defining form Φ=a_d∘ν fixed as in §4") before the sign; uniqueness via zero set of c−c∘σ |
| 10 Lemma 3.1 | unchanged; parenthetical noted vacuous; q≡−1 (mod r) in the proof |
| 11 Lemma 3.2 | semisimple / characteristic-polynomial step added |
| 12 Lemma 4.1 | rays [s],[t],[s+μt] pairwise distinct; Q_d elliptic by direct nondegeneracy and q²+1-point count (type list); q+1 tangents exhaust; symmetric statement for a′ |
| 13 Lemma 4.2 | unchanged (ω for the element of K) |
| 14 Lemma 5.1 | unchanged; χ(t,s) convention stated after (4) |
| 15 Lemma 5.2 | statement strengthened: every line not through 0 contains both a square and a non-square; proof sentence |
| 16 Lemma 5.3 | unchanged |
| 17 Lemma 5.4 | O=∅ ends with the direct parity contradiction u⁻(z)=k(z)−k(η₀z) odd; not via C and Theorem 1.2 |
| 18–20 Lemmas 6.1–6.3 | Lemma 6.2: root multiplicities sentence; Lemma 6.3: nonzero γ⁻¹+γz and exactly two γ per direction |
| 21 Remark 6.4 | distinction derivation of (5) / geometric conclusion; exact values cited with `yspan_exact_small.py` and the FFT check |
| 22 Remark 8.1 | sign formula with o∈P0 convention and θ→ϑ, A→B; modular-rank wording (deficiency indicative only); duplicate sentence removed; "open" kept |
| 23–24 Problems 8.2–8.3 | 8.2: non-trivial proper subgroup, 0<x<q²+1, q=7 case settled by uncertified CP-SAT + [B25] (preprint), residues {4,5} noted |
| 25 Remark 8.4 | point counts corrected: n_R=(q+1)/2, n_P=(2q²+q−1)/2 on Q\{R}; six BD/complement values; not BD/complement for odd q>3; q=3 not asserted; P∈Q\{R} loses PR |
| 26 §7 computations | enumeration identification by the q+2 counting argument (2(q+1) classes per orbit of S/C0), T-pattern identification from Lemma 4.1, structure_check loop wording, yspan ψ_m domains, middle-parameter consistency (q=7 uncertified INFEASIBLE), full.log gap pointer |
| 27 §9–§11 | rewritten for r2–r4 (both machines; strict comparator; independent program prime q; controls; limits) |
| 28 (P1)–(P6) | (P4) rational-valued; (P6) field size N; (P5) summation variable λ; (P3) one-line proof added |

Coverage limits of this audit are unchanged (see above); [BD99] is still read only through
its abstract and the survey, and that is stated in §9.1 and §10.


### Reconciliation for r5–r6 (final local wording)

- §1: "Part (a) of Theorem 1.2 is an application of [Bcoll, Theorem 6.5] through Lemma 3.1; for odd
  q the consequence for C is [Bcoll, Corollary 6.6] (part (a) with r=2), and for even q it follows
  from part (b); part (b) is the elementary spread-orbit argument of §3 (for an element of prime
  order it overlaps [Bcoll, Theorem 6.2])."
- Theorem 1.1 proof: distinctness by the direct computation c−c∘σ = ±(ε/q)η∘Φ′ for the two
  weight functions; the intersections with Tan(Q′), Sec(Q′) distinguish the four.
- (P3): the equal split of the off-Q points is justified by the tangent count.
- Lemma 5.2: the norm sum is evaluated by completing the square (sum variable u), and the
  both-values conclusion follows because a constant sign would give ±q ≠ ±1.
- Remark 8.1: the sign ϑ is derived through the displayed identity; the "first version" sentence
  is qualified as a proof under a rank condition.
- Problem 8.2: residues at q=13 (0,1,7,8; up to complementation 0,8; C₀-invariant 7,8) and
  q=7 (4,5); [B25] described as a separate classification statement.
- §7: identities bullet (first identity of Lemma 5.2, difference identity of Remark 8.1, items
  (i)/(ii), spread-branch note), parts.py defaults and relaxed.py, ψ_m with g generator and
  primitive ζ; §9: comparator, controls, independent identification, software versions.
- Records: STATEMENT_SHEET reconciled for r6; SUPPLEMENT_ERRATA items 7, 13, 14; SCOUT §5.

## Lean core (v5, round 10): declaration-by-declaration audit

Object: the paper text r10 (hash in `records/frozen_revision_r10.txt`) §9.6 and §§4–6 against the Lean tree `lean/` (library `BD`, project `bruenDrudge`, commit `bf56c8ac2af7cd3719df75c95535323c49e001f3`). Method: for each numbered statement with a Lean counterpart, the declaration(s) listed in `Check.lean` are the source side; S says what the declaration states (read from the Lean source), C compares with the printed sentence. A statement is *equivalent* when the two say the same thing after the identifications of §4 (the field model: `L` an `F`-algebra with `|L|=|F|^2`, `e` a non-square, `ν(l,l')=l²−e l'²`, a line a 2-dimensional subspace, `IsCLClass` the weight condition with `x=Σc`), *weaker* when the Lean states a consequence only, and *partial* when only part is formalised.

All rows were read from the Lean source in `lean/BD/` (no Lean name was taken from the author's README alone). Not covered: the proof terms and the battery numbers (those are layers 1–9, §9.6 and `records/lean_battery/`).

| printed item | Lean declaration(s) | S (source side) | C | verdict |
|---|---|---|---|---|
| (P1) weights | `weights_unique`, `clWeight_invariant`, `weight_formula` | unique rational `c` with `∑_{P∈ℓ} c = [ℓ∈L]`; invariance under collineations; `(q²+q)c(P) + Σc = n_P^L` | the formula is (P1) rearranged with `x=Σc`; invariance as stated | equivalent |
| (P2) residue, (1) | `penttila`, `lines_in_plane`, `residue_congr`, `x_int`, `kdiff` | `n_P + m_π = Σc + (q+1)|{ℓ∈L: P∈ℓ⊂π}|`; all `n_P` congruent mod `q+1`; `Σc ∈ ℤ`; `q c(P) = q c(P₀) + D(P)` with `D(P)=(n_P−n_{P₀})/(q+1) ∈ ℤ` | `D(P)=k_P−k_{P₀}`; with `x=Σc` this is (P2) and (1) | equivalent |
| (P3) Bruen–Drudge | `bd_isCLClass`, `bd_compl_isCLClass`, `bd_isCLClass_weights`, `line_types`, `card_ptsOn_line`, `isometry_orbits`, `tangentCount_const`, `refl_isometry`, `exists_isometry_singular`, `exists_isometry_of_eq` | for a quadratic form with no line in odd characteristic, `BD^ε` is a CL class with weights `½1_Q+ε/(2q)η∘Φ` and its complement is a CL class (`bd_compl_isCLClass`, through `isCLClass_compl`); line types (2,1,0 singular points; `η∘Φ` sums); points of a line number `q+1`; `O(Φ)` is transitive on `Q`, on `{η∘Φ=1}`, on `{η∘Φ=−1}`; tangent count is constant on `Q` | `bd_isCLClass` proves the class property directly from the weights; the two identities (2) are the per-line-type statement `line_types` | equivalent |
| (P4) Radon inversion | `radon_identity`, `radon_inversion` | `Σ_d Σ_t f(v+t d) = q f(v) + Σf` over the `q+1` directions; a function on `F×F` with zero sum on every line is zero | (P4) is the second statement; the identity is the displayed formula | equivalent |
| (P5) character sums | `sum_eta_affine`, `sum_eta_mul_affine`, `sum_eta_sq_sub`, `sum_eta_binary`, `sum_eta_quadratic`, `card_binary_zeros` | the sums of (P5); a nondegenerate binary quadratic form has `1+(q−1)(1+η(Δ))` zeros in `F²` | same formulas (variables renamed) | equivalent |
| §4 model, (3), (4) | `nu`, `mulK`, `phiA_apply`, `phiA_noLine`, `card_quadric`, `sum_eta_phiA`, `bdWeight_total`, `bd_classes_C0`, `C0_orbit_iff`, `C_orbit_iff`, `weight_const_on_rays`, `nu_transversal`, `equation4`, `equation4_symm` | `ν(l,l')=l²−e l'²` is the definition; `Q_d` has no line and `q²+1` points; `Σ_P η(Φ_a(P))=0`; `Σ_P bdWeight = (q²+1)/2`; `BD^ε(Q_d)`, complements are `C₀`-invariant; `C₀`-orbits = rays, `C`-orbits = directions; weights constant on rays; `ν(l,λl')=l²+λ²(−e l'²)`; the line sum identity (4) in point form | (3), (4) and the orbit statements as printed; `bd_classes_C0` includes invariance of both BD and complement | equivalent |
| Lemma 4.1 | `equation4` (plus the proof's `nu_transversal`) | only equation (4), the line sum over `ℓ(s,t)`, is a stated theorem | the geometric description (`ℓ(s,t)` has 1 point on `[s]`, 1 on `[t]`, 2 on each `[s+μt]`; tangent identification) is not a separate Lean statement | partial (the consequence used) |
| Lemma 4.2 | `lineW`, `lineVec`, `nu_lineVec`, `tauE`, `nu_tauE`, `tauE_map_lineW`, `sum_lineW` | the line `b·m(l,l')` as `range α ↦ b(αl, α^q l')`, `ν` of its points `α²s+α^{2q}t`, the pairing `τ` with `ν(τv)=η₀ν(v)` and `τ²=η₀`, `τ` maps the line to itself | (i)–(ii) in the form used by Lemma 6.1; the `Y(s,t)` form of (iii) is not formalised | partial |
| Lemma 5.1 | `lemma51_i`, `four_lines`, `lemma51_ii`, `lemma51_iii`, `sum_Cray`, `two_sum_Cray` | `[ℓ∈L] ≡ D(l)+D(l')+n_{P₀}−x (mod 2)`; exactly two of the four lines (sum of the four indicators `=2`); `¬(D-lines of both l² and −e l'² equal)` | `D = k−k_{P₀}` and `n_{P₀}≡ρ (mod 2)` give the printed `φ(s)+φ(t)+x−ρ`; (iii) is the printed `O⊆P₀ or O⊆P₁` in contrapositive point form | equivalent |
| Lemma 5.2 | `lemma52`, `lemma52_second`, `affine_sum_depends`, `card_nonsquares_L`, `affine_line_square_nonsquare` | the two line-sum identities with `Cray`; the `u`-sum on an affine line depends only on the direction and on `η(a v)`; every affine line not through 0 contains a square and a non-square | the two identities are `2Σ_μ u(t+μs)+w(d)=q(χ(s,t)+χ(η₀s,t))` and its symmetric form; the rest as printed | equivalent |
| Lemma 5.3 | `lemma53`, `lemma53_P1` | for `l≠0` with the `l²`-ray in `O` (resp. `−e l'²`-ray), `∃ ε=±1`, `ℓ(s,t)∈L ↔ η(a(−e l'²))=ε` for all `l'≠0` (resp. `P₁` form) | written for the chosen transversal `l` (resp. `l'`), as the printed proof uses | equivalent |
| Lemma 5.4 | `O_nonempty`, `O_P0_le_one`, `O_P1_le_one`, `chi_sum_one`, `affine_sum_of_O_empty`, `card_eta_prod`, `exists_form_vanishing`, `affine_sum_notO` | `O≠∅`; at most one direction of `P₀` in `O`; at most one of `P₁` in `O` | with `lemma51_iii` these give `|O|=1`; no one-line `|O|=1` theorem exists | equivalent (three components) |
| (5) | `equation5`, `equation5_P1` | `∃ ε=±1: C(y)−C(η₀y)=(ε/q)η(a(y))` for all `y`, both cases `o∈P₀` and `o∈P₁` | equation (5) with `C=u/q` (so `C(y)−C(η₀y)=u⁻(y)/q`) | equivalent |
| Theorem 1.4 | `theorem14a`, `theorem14a_points`, `theorem14a_unique`, `lineSum_of_points`, `tangents_of_lineSum`, `mem_image_sigma_iff`, `theorem14` | `∃ a≠0, ε=±1`: (a) `c(P)−c(σP)=(ε/q)η(Φ_a(P))` for every `σ` = multiplication by `b` with `ν(b)=η₀`; (b) `¬(W∈L↔∃W'∈L, σW'=W) ↔ W∈T⁺∪T⁻` and `W∈T⁺∪T⁻ → (W∈L↔W∈T^ε)`; `ker a` unique; under `0<x<q²+1` | (a) for all `σ` in `C∖C₀` (the paper writes `σ` for the one induced by `a₀`; the `C₀`-invariance gives the rest); (b) is `L△L^σ=Tan(Q)` and `L∩Tan(Q)=T^ε(Q)` | equivalent (stronger in (a) for all `σ` in the coset) |
| Lemma 6.1 | `lemma61`, `line_parity`, `etaSum_zero_of_tau`, `card_singOn_of_tau`, `ortho_alpha` | for a line `W` paired by `τ`: `Σ_{v∈W, v≠0} (w−w_*)(ν v) = 0` with `w_*(y)=qδ_o(y)` if `c₃=0`, `2q/(q+1)−qδ_o(y)` if `c₃=1` | equivalent to the printed `Σ_{d∈Y} w(d) = q[o∈Y]` (resp. `q[o∉Y]`) for `Y` the directions of a paired line; printed as an equation in the vector model | equivalent (vector form) |
| Lemma 6.2 | `lemma62`, `inner_eq`, `inner_ne_re`, `sum_mulChar_ratio`, `card_eq_pairs`, `fixed_mem_F`, `sum_mulChar_eq_zero` | from `Weil3`: for `ψ` with `ψ|_{F^*}=1`, `ψ²≠1`: `∃ z` non-square with `S(z)≠0` | the printed Lemma 6.2 has the stronger bound `Σ_{z ns}|S(z)|² ≥ (q+1)²`; Lean proves the non-vanishing consequence, from `Weil3` (not from `WeilBoundSplit` directly) | weaker |
| Lemma 6.3 | `lemma63`, `ghat_mul_sum`, `inversion` | from `Weil3`: an `F^*`-invariant `G` on `L` with zero sums over every `{c α²}` and every `{c(α²+α^{2q}z)}` (c≠0) satisfies `G y = 0` for `y ≠ 0` | dual form of "the indicators of `𝒴` span" (determination of `w` from its sums) | equivalent (dual form) |
| Theorem 1.1, "if" part | `bd_satisfies_theorem11` | `BD^ε(Q_d)` and its complement are CL classes, `C₀`-invariant, contain and miss a line, `Σ bdWeight=(q²+1)/2` | same; distinctness of the `4(q+1)` classes is not claimed in Lean | equivalent (without distinctness) |
| Theorem 1.1, "only if" part, `C₀` | `theorem11_only_if` (hypothesis `Weil3`), `weil3_of_weilBoundSplit`, `theorem11C0_of_weil` (hypothesis `WeilBoundSplit L`) | a CL class invariant under `C₀`, containing and missing a line, is `bdSet(φ_a,ε)` or `bdComplSet(φ_a,ε)` for some `a≠0`, `ε=±1`; from `WeilBoundSplit L` (P6 as stated in §2 for split polynomials) | Theorem 1.1 for `C₀`, with (P6) as an explicit hypothesis; the general cyclic subgroup is not covered | equivalent for `C₀` (hypothesis (P6)) |
| Theorem 1.2, `C₀` consequence | `theorem12_C0`, `theorem12_C0_half`, `no_line_of_x_zero`, `x_eq_half_mul`, `card_ray`, `axis_exists`, `axis_unique`, `card_nonzero_squares`, `gcd_sq_add_one_odd`, `gcd_sq_add_one_even`, `eq_half_of_dvd` | a `C₀`-invariant CL class has `x ∈ {0,(q²+1)/2,q²+1}`; if it contains a line and misses one, `x=(q²+1)/2` | the consequence of Theorem 1.2 for `H=C₀` (via `gcd(C₀,q+1)=1`); parts (a), (b) for general `H` are not formalised | weaker (the `C₀` case only) |
| (P6) | `WeilBoundSplit` (definition), `Weil3` (definition) | `WeilBoundSplit K`: `‖Σ θ(f)‖ ≤ (d−1)√|K|` for `θ` of order `m>1`, `f≠0` split, not a constant times an `m`-th power, `d` distinct roots | matches (P6) for split `f`; not proved | hypothesis |
| not formalised | — | — | Lemma 3.1, Lemma 3.2, Corollary 1.3, the general forms of Theorems 1.1 and 1.2, distinctness of the `4(q+1)` classes, the tangent identification of Lemma 4.1, the `Y(s,t)` form of Lemma 4.2(iii), Remark 6.4, Remark 8.1, Problems 8.2–8.3, Remark 8.4, §7 | — |
