# STATEMENT_SHEET — numbered statements, sources, checks

Paper: `PAPER.md` (house format of the author's manuscript of 27 December 2026), with a Lean 4
core (`lean/`, project `bruenDrudge`, commit `bf56c8ac2af7cd3719df75c95535323c49e001f3`; §9.6 of
the paper). The "Lean" column names the declarations of the field model of §4 that carry the
statement (— where there is none); the Lean core proves Theorem 1.1 for $C_0$ from the
hypothesis `WeilBoundSplit L`, Theorem 1.2 for $C_0$, Theorem 1.4, and Lemmas 4.1, 4.2 (in part),
5.1–5.4, 6.1–6.3 (see §9.6 for what is assumed and what is not formalised).
Sources: the paper's own prose proof ("prose"), the deposited computation, the cited papers,
the Lean declarations, and the checks in `REPRO.md` / `records/repro/`.

| label | statement (short) | status | Lean | source / check |
|---|---|---|---|---|
| (1) | residue equation: Σ_{P∈ℓ} k_P = x − ρ + q χ_L(ℓ) | cited (claim sheet C22) | `residue_congr`, `x_int`, `kdiff` | (P2) [Pe91]; used in the proofs of Lemmas 3.1, 5.1, 6.1; no direct identity test in the shipped programs (the enumeration model of §7 is built on (1); `structure_check.py` tests tangency types (1)–(2) only — its residue item (3) is in the docstring, not in the code; `SUPPLEMENT_ERRATA.md` §1
| (2) | Bruen–Drudge identities: Mᵀ(η∘Φ/q) = χ_{T⁺} − χ_{T⁻}; Mᵀ 1_Q = 2χ_Sec + χ_Tan | cited [BD99]; the class property is proved in one line from (2) in (P3) | `bd_isCLClass`, `bd_isCLClass_weights`, `bd_compl_iff`, `line_types` (line sums) | (P3); `bd_check.py` q ≤ 11 on all 4(q+1) classes; `identities.py` (B) q ≤ 13
| (3) | ν(l + ωl′) = l² − e l′² | prose proof | definition `nu`; `nu_transversal` | §4; `identities.py` (M) q ≤ 13 (a ray-pattern check of the transversal, not a direct test of the equation)
| (4) | u(s) + u(t) + 2 Σ_{μ∈(F*)²} u(s+μt) = q χ(s,t) | prose proof | `equation4`, `equation4_symm`, `weight_const_on_rays` | Lemma 4.1 + (P1); `identities.py` (M) and (T2) q ≤ 13; `bd_check.py` (d) q ≤ 11
| (5) | u⁻(z) = ε_o η(a_o(z)) | prose proof | `equation5`, `equation5_P1`, `theorem14a` | proof of Theorem 1.4; `bd_check.py` (a) q ≤ 11 (all classes)
| **Theorem 1.1** | q odd, 0<x<q²+1, cyclic stabiliser of order (q²+1)/2 ⇒ x=(q²+1)/2 and L is BD or complement; classes stabilised by C0 are exactly the 4(q+1) BD±(Q), Ext(Q)∪T±(Q) | prose proof (§§4–6) | `theorem11C0_of_weil` (from `WeilBoundSplit L`), `theorem11_only_if` (from `Weil3`), `bd_satisfies_theorem11`; $C_0$ only | proof in the paper; computation confirms for q ≤ 31 (`census.py` logs); independent re-implementation q=3,5,7; gate C1 NONE-FOUND |
| **Theorem 1.2** | H ≤ S: (a) gcd(\|H\|,q+1)>1 ⇒ x∈{0,q²+1}; (b) gcd(\|H\|,q+1)=1 ⇒ \|H\| \| x; consequences | (a) cited [Bcoll, Theorem 6.5] through Lemma 3.1; (b) prose (elementary, overlaps [Bcoll, Theorem 6.2] for prime order); the consequence for C for odd q is (a) with r=2 ([Bcoll, Corollary 6.6]), for even q from (b) | `theorem12_C0`, `theorem12_C0_half`; $C_0$ only | proof in §3; gate C2 EXISTS-PARTIAL (concordance) |
| **Corollary 1.3** | (a) primitive-prime-divisor elements lie in a Singer cycle, order divides gcd(x,q²+1), coprime to q+1; (b) q even, q²+1 prime ⇒ q²+1 ∤ \|G\|; (c) q odd, (q²+1)/2 prime ⇒ (q²+1)/2 \| \|G\| iff BD or complement | prose corollary | — | proof §3 from Theorem 1.1, Theorem 1.2, Lemma 3.2; gate C3 EXISTS-PARTIAL |
| **Theorem 1.4** | unique Q ∈ Q and sign ε with (a) c(P) − c(σP) = (ε/q)η(Φ(P)); (b) L △ L^σ = Tan(Q), L∩Tan(Q)=T^ε(Q), L^σ∩Tan(Q)=T^{−ε}(Q) | prose proof (§5) | `theorem14`, `theorem14a`, `theorem14a_points`, `theorem14a_unique` | proof in the paper; `bd_check.py` (a)–(c) q ≤ 11; gate C4 NONE-FOUND |
| **Lemma 3.1** | g stabilises L and fixes every line of a spread Σ′, r prime \| q+1 divides all ⟨g⟩-orbit lengths ⇒ x∈{0,q²+1} | cited [Bcoll, Theorem 6.5] | — | proof quoted from [Bcoll] with the vacuous parenthetical; gate C5 EXISTS-FULL |
| **Lemma 3.2** | primitive prime divisor r of q⁴−1: order divisible by r ⇒ unique Singer cycle; q odd: cyclic subgroups of order (q²+1)/2 conjugate to C0 | prose proof; elementary | — | proof §3 (Zsigmondy [Zs], centraliser of an irreducible element); not claimed as a contribution; gate C6 NONE-FOUND |
| **Lemma 4.1** | the line ℓ(s,t): one point on [s], one on [t], two on each [s+μt] (μ non-zero square); every ([s],[t]) ∈ S0×S1; tangent lines of Q_d for [s] on d ∈ P0 | prose proof | partial: `equation4`, `equation4_symm`, `nu_transversal` | proof §4; `identities.py` (M) q ≤ 13; gate C7 NONE-FOUND |
| **Lemma 4.2** | m(l,l′): (i) a line, rays [α²s+α^{2q}t] and directions ⟨γ⁻¹s+γt⟩; (ii) α and a0α on the two rays of one direction, at most two points per direction; (iii) the line of Lemma 4.2(iii) with directions Y(s,t) | prose proof | partial: `lineW`, `nu_lineVec`, `tauE`, `nu_tauE`, `tauE_map_lineW`, `sum_lineW` | proof §4; `jlines.py` (1)–(3) q ≤ 17; gate C8 NONE-FOUND |
| **Lemma 5.1** | (i) χ(s,t) ≡ φ(s)+φ(t)+c0 (mod 2); (ii) exactly two of the four lines; (iii) O ⊆ P0 or P1 | prose proof | `lemma51_i`, `lemma51_ii`, `four_lines`, `lemma51_iii` | proof §5; `identities.py` (T1) q ≤ 13; gate C9 NONE-FOUND |
| **Lemma 5.2** | affine-line u-sums; sum on an affine line depends only on direction and side; every such line contains both a square and a non-square of L (in particular P0-lines a non-square, P1-lines a square) | prose proof | `lemma52`, `lemma52_second`, `affine_sum_depends`, `affine_line_square_nonsquare`, `card_nonsquares_L` | proof §5; `identities.py` (T2)–(T4) q ≤ 13; gate C10 NONE-FOUND |
| **Lemma 5.3** | o ∈ O∩P0, [s] on o: sign ε_o with χ(s,t)=1 iff η(a_o(t))=ε_o (and symmetric form) | prose proof | `lemma53`, `lemma53_P1` | proof §5; `bd_check.py` (b) q ≤ 11; gate C11 NONE-FOUND |
| **Lemma 5.4** | \|O\| = 1 | prose proof | `O_nonempty`, `O_P0_le_one`, `O_P1_le_one` (with `lemma51_iii`) | proof §5; gate C12 NONE-FOUND |
| **Lemma 6.1** | ∃ c3 ∈ {0,1}: Σ_{d∈Y} w(d) = q[o∈Y] (c3=0) or q[o∉Y] (c3=1) for every Y ∈ 𝒴 | prose proof | `lemma61` | proof §6; `bd_check.py` (c) q ≤ 11; `jlines.py` (4) q ≤ 11; gate C13 NONE-FOUND |
| **Lemma 6.2** | ψ character of L* trivial on F*, ≠ 1, η_L: Σ_{z non-square} \|S(z)\|² ≥ (q+1)²; S(z) ≠ 0 for some non-square z | prose proof using (P6) | `lemma62` (weaker: `S(z) ≠ 0` for some non-square $z$; from `Weil3`) | proof §6; `yspan.py` (a)–(c) for the 30 odd prime powers q ≤ 101; gate C14 NONE-FOUND |
| **Lemma 6.3** | indicator functions of 𝒴 span all complex functions on P(L) | prose proof | `lemma63` (from `Weil3`) | proof §6; `yspan.py` (d) rank q+1 for q ≤ 31; gate C15 NONE-FOUND |
| **Remark 6.4** | q=3: bound 16, min 32; q=5: bound 36, min 48 | computed | — | `yspan.py` logs (`yspan.log`: q=3 32.0; q=5 48.0; bounds 16, 36); gate C16 NONE-FOUND |
| **Remark 8.1** | superseded rank condition; verified modulo a prime for odd q<2000 (a spanning pair exists; all directions B tested for q≤349; four B have rank q−1 modulo the primes tried at q=169, 289); open | computation (superseded) | — | `superseded/`; the q≤61 slice reproduced (`REPRO.md`); gate C18 NONE-FOUND (concordance wording: deficiency modulo the primes tried) |
| **Problem 8.2** | classes with 0<x<q²+1 stabilised by a non-trivial proper subgroup of C0 (q=13: order 5 not searched, r=17: x=85 remains up to complementation; q=7 order 5: x=5,10 excluded by the searches of §7, x=15,20 by [GM14], x=25 no further classes subject to the uncertified CP-SAT result) | open problem | — | gate C19 NONE-FOUND; §9.2; [B25, Theorem 1.1] is a separate classification statement |
| **Problem 8.3** | q even: classes under a proper subgroup of C (q=8, order 5: x=20, 25 remain) | open problem | — | gate C19 NONE-FOUND |
| **Remark 8.4** | for odd q>3 the condition of Theorem 1.4(b) does not force BD; after the exchange n_R=(q+1)/2, n_P=(2q²+q−1)/2 on Q\{R}, not a BD class or complement for odd q>3 (the case q=3 is not asserted) | cited + short argument | — | [GMP18] derivation; [Ih24, §5.1.2]; point counts from (P1)–(P3); gate C20 EXISTS-FULL |
| §7 computations | enumeration q≤31 normalised; q≤19 unnormalised; q≤11 without modular filter; parts T q≤29; relaxed q≤9; Y q=5: 12579; identities q≤13, Lemma 4.2 q≤17; yspan q≤101 (rank q≤31); bd_check q≤11; group C q≤49; subgroups listed; middle parameters not settled | computation | — | reproduced from the fresh unpack on two independent machines and compared with the shipped logs (`REPRO.md`, `NUMBERS.md`); independent re-implementation q=3,5,7; gate C17 NONE-FOUND |
| §10 prior art | search record 28 December 2026; gate 22 rows REFRAME; what is new | record | — | `GATE.md`, `SCOUT.md`, `scout_raw/`; gate C21 NONE-FOUND |

**Not formalised.** (P6) itself (Weil's bound is the hypothesis `WeilBoundSplit L`), Lemma 3.1, Lemma 3.2, Corollary 1.3, the general form of Theorem 1.1 (arbitrary cyclic subgroup of order $(q^2+1)/2$; reduces to $C_0$ by Lemma 3.2), Theorem 1.2 for a general subgroup, the distinctness of the $4(q+1)$ classes, the tangent identification of Lemma 4.1 and the $Y(s,t)$ form of Lemma 4.2(iii), Remark 6.4, Remark 8.1, Problems 8.2–8.3, Remark 8.4, the computations of §7 and the search record of §10. Records: `LAYER14.md` (declaration-by-declaration audit), `LAYER13_BLIND.md` stage 6 (blind Lean restatement), `records/lean_battery/` (battery report), `records/lean_gate/` (`gate_last.log`).

**Internal apparatus.** Numbered statements (printed order): Theorem 1.1, Theorem 1.2,
Corollary 1.3, Theorem 1.4, Lemma 3.1, Lemma 3.2, Lemma 4.1, Lemma 4.2, Lemma 5.1, Lemma 5.2,
Lemma 5.3, Lemma 5.4, Lemma 6.1, Lemma 6.2, Lemma 6.3, Remark 6.4, Remark 8.1, Problem 8.2,
Problem 8.3, Remark 8.4. Equations (1)–(5); sections 1–11 and subsections 9.1–9.6. Every
cross-reference resolves (`namecheck.py`).


## Final-text reconciliation (r6)

The sheet was reconciled with the final text (hash in `records/frozen_revision_r12.txt`; r10 added the Lean column and the section 9.6 records): the
remarks and problems rows above follow the final wording (Remark 8.4 odd q>3 only; Problem
8.2 with the q=7/q=13 residues and the uncertified CP-SAT wording; Remark 8.1 with B);
Theorem 1.2 distinguishes the odd-q involution consequence from the even-q case (b);
equation (3) and Lemmas 4.1–4.2 use ω; §7's computation row follows the final bullet text
(parts.py defaults, relaxed.py, the iteration counts of structure_check.py).
