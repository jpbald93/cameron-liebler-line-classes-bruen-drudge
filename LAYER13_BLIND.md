# LAYER13_BLIND — blind restatement of the numbered statements

Text: the mathematical part of the house text before the notation rename (F → Φ) and the clarifying sentences of review round 1 (definitions and the numbered statements
of Theorems 1.1, 1.2, Corollary 1.3, Theorem 1.4, Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3,
Remark 6.4, Remark 8.1, Problems 8.2–8.3, Remark 8.4, equations (1)–(5)) was extracted from
`PAPER.md` by `layer13/blind_text_r1.md` (18,620 chars; the frozen r1 for review differs from it only by the Φ rename and the clarifying sentences): all proofs, the computations section,
the verification, prior art, acknowledgements and references removed; citation brackets
stripped; the section headings "proof of Theorem 1.4" / "proof of Theorem 1.1" neutralised.
No Lean names exist in the blind text (as it was before the round-10 Lean addendum; the Lean blind restatement is Stage 6), and no repo URL appears in the blind text
(checked: 0 occurrences of Bcoll / BD99 / CL82 / Pe91 / Ih24 / Eb85 / §9 / §10 / SCOUT / GATE).

Blind writer: `gemini-4-argon` (one of the layer-12 reviewer families; the assistant that wrote the paper is the author's own manuscript tool),
given only the blind text with the instruction to restate each numbered statement as a
self-contained LaTeX proposition with all hypotheses and quantifiers explicit, to add no
results and no proofs, and to list ambiguities. Prompt `layer13/prompt_blind_argon.txt`;
raw answer `layer13/BLIND_RESTATEMENT_ARGON.raw.md` (21,639 chars, 108 s,
2026-12-28T03:14:42–03:16:31Z, no other source or tool). It produced 20 numbered
`proposition[Label]` restatements (every bold label of the text) and restatements of
equations (1)–(5), plus a list of five ambiguities.

## Comparison, item by item

| item | blind restatement | comparison with the printed statement |
|---|---|---|
| Eq (1) | needs $n_P$ congruent mod $q+1$ to $\rho$, $k_P=(n_P-\rho)/(q+1)$, $q\,c(P)=k_P-(x-\rho)/(q+1)$, $\sum_{P\in\ell}k_P=x-\rho+q\chi_{\mathcal L}(\ell)$ | identical |
| Eq (2) | $M^\top(\tfrac1q\eta\circ\Phi)=\chi_{T^+}-\chi_{T^-}$, $M^\top\mathbf 1_Q=2\chi_{\mathrm{Sec}}+\chi_{\mathrm{Tan}}$ | identical (notation: blind text uses $F$ for the form, as in r1; see reconciliation) |
| Eq (3) | $\nu(l+\epsilon l')=l^2-e\,l'^2$ | identical |
| Eq (4) | $u(s)+u(t)+2\sum_{\mu\in(F^*)^2}u(s+\mu t)=q\,\chi(s,t)$ for $([s],[t])\in S_0\times S_1$ | identical |
| Eq (5) | $u^-(z)=\varepsilon_o\,\eta(a_o(z))$ for $z\in L^*$ | identical |
| Theorem 1.1 | q odd; CL class, parameter x, 0<x<q²+1; cyclic subgroup of order (q²+1)/2 of PGL(4,q) ⇒ x=(q²+1)/2 and BD or complement; classes stabilised by C0 are exactly the 4(q+1) classes BD±(Q), Ext(Q)∪T±(Q), Q∈Q | identical |
| Theorem 1.2 | H ≤ S stabilising L: (a) gcd(\|H\|,q+1)>1 ⇒ x∈{0,q²+1}; (b) gcd(\|H\|,q+1)=1 ⇒ \|H\| \| x; the C/C0 consequences | identical |
| Corollary 1.3 | (a) primitive-prime-divisor element in G lies in a Singer cycle, order divides gcd(x,q²+1), coprime to q+1; (b) q even, q²+1 prime ⇒ q²+1 ∤ \|G\|; (c) q odd, (q²+1)/2 prime ⇒ (q²+1)/2 \| \|G\| iff BD or complement; q-lists | identical |
| Theorem 1.4 | unique Q ∈ Q and sign ε∈{+1,−1}: (a) c(P)−c(σP)=(ε/q)η(Φ(P)); (b) L△L^σ=Tan(Q), L∩Tan(Q)=T^ε(Q), L^σ∩Tan(Q)=T^{−ε}(Q) | identical (blind text writes $F$ for the form) |
| Lemma 3.1 | L CL class; g stabilises L and fixes every line of a spread Σ′; r prime \| q+1 divides all ⟨g⟩-orbit lengths ⇒ x∈{0,q²+1} | identical |
| Lemma 3.2 | r primitive prime divisor of q⁴−1 (Zsigmondy); an element whose order is divisible by r lies in exactly one Singer cycle; q odd: cyclic subgroups of order (q²+1)/2 conjugate to C0 | identical |
| Lemma 4.1 | line ℓ(s,t): one point on [s], one on [t], two on each [s+μt] (μ a non-zero square); all ([s],[t]) ∈ S0×S1; lines with [s] on d ∈ P0 are tangent to Q_d at the points of a∩Q_d | identical |
| Lemma 4.2 | (i) m(l,l′) a line, parameter α on ray [α²s+α^{2q}t], direction ⟨γ⁻¹s+γt⟩, γ=α^{q−1}∈U; (ii) α, a0α on the two rays of one direction, at most two points per direction; (iii) line for s, t with s/t non-square, directions Y(s,t) | identical |
| Lemma 5.1 | (i) χ(s,t) ≡ φ(s)+φ(t)+c0 mod 2; (ii) exactly two of the four lines in L; (iii) O ⊆ P0 or P1 | identical |
| Lemma 5.2 | the two affine-line identities; the u-sum depends only on direction and side; every such line in P0 (P1) contains a non-square (square) | identical |
| Lemma 5.3 | o ∈ O∩P0, [s] on o: sign ε_o with χ(s,t)=1 iff η(a_o(t))=ε_o for all [t]∈S1; symmetric form | identical |
| Lemma 5.4 | \|O\|=1 | identical |
| Lemma 6.1 | ∃ c_3 ∈ {0,1}: Σ_{d∈Y} w(d)=q[o∈Y] (c_3=0) or q[o∉Y] (c_3=1) for all Y∈𝒴 | identical |
| Lemma 6.2 | ψ character of L* trivial on F*, ≠ 1, η_L; S(z)=Σ_{γ∈U} ψ(γ⁻¹+γz); Σ_{z non-square}|S(z)|² ≥ (q+1)²; S(z)≠0 for some non-square z | identical |
| Lemma 6.3 | indicators of 𝒴 span all complex functions on P(L) | identical |
| Remark 6.4 | the proof of Theorem 1.4 uses only ℓ(s,t) and Σu(r)=q; last step uses lines of Lemma 4.2, spread lines, \|O\|=1; q=3: 16 and 32; q=5: 36 and 48 | identical in content; the blind writer reads the 32/48 as the smallest value of Σ_z\|S(z)\|² over the characters ψ (the intended reading; verified by `yspan.py`: q=3 min 32, q=5 min 48) |
| Remark 8.1 | the a,b-ansatz with h_{s,t}; ⟨w,h_{s,t}⟩=0 on o, ⟨w∓qδ_o,h_{s,t}⟩=0 otherwise; spanning rank condition; verified for odd q<2000 (all A for q≤349; four A for q=169, 289); open | identical (the blind text has no §7, hence "§7" dropped) |
| Problem 8.2 | classes stabilised by a proper subgroup of C0; r \| x; q=13, (q²+1)/2=5·17, r=17: only x=85 | identical |
| Problem 8.3 | q even, proper subgroup of C: none for order 13 at q=8; order 5: only x=20, 25 remain | identical |
| Remark 8.4 | the group is needed; R∈Q, tangent plane π; exchange secants/externals in BD^ε(Q) changes the vector by χ_{line(π)}−χ_{star(R)}; same parameter (q²+1)/2; same tangent lines | identical |

All 20 numbered statements and the 5 equations are restated faithfully; there is no
DIFFERENCE. The proof-free blind restatement (r1, before the round-10 Lean core) is prose/LaTeX only (at that time no Lean object existed for
this paper).

## Ambiguities reported by the blind writer and dispositions

1. **$F$ used for the base field and for the quadratic form.** Valid observation: r1 wrote
   "an elliptic quadric $Q$ with quadratic form $F$" and "$F=\mathbb F_q$". **Applied**:
   in the frozen text the quadratic form is renamed $\Phi$ (and $\Phi_d=a_d\circ\nu$); the
   field stays $F$. A notation renaming only; no statement changes.
2. **$w_*$ undefined in Remark 8.1.** Artefact of the blind text: $w_*$ is defined in the
   proof of Theorem 1.1 (before Remark 6.4), which was removed from the blind text. No change.
3. **"§7" in Problem 8.2.** Artefact: §7 (Computations) was removed from the blind text. No change.
4. **Iverson bracket $[o\in Y]$.** Valid: the paper used the bracket without defining it.
   **Applied**: §6 now says "Throughout, $[E]$ denotes the indicator of a condition $E$".
5. **$h_{s,t}$ depends on the representatives $s,t$.** Valid: replacing $t$ by $\eta_0t$
   multiplies $h_{s,t}$ by a sign. **Applied**: Remark 8.1 now says "(for chosen
   representatives $s,t\in L^*$; another choice multiplies $h_{s,t}$ by a sign)".

## Final-text reconciliation

The blind restatement was made from the house text as it stood at 03:13Z (it uses $\epsilon$ for the element of $K$ that is now $\omega$, and the pre-rename $F$ for the quadratic form; before the Φ rename and the round-1 clarifying sentences; the frozen revision r1 for review has `PAPER.md` sha256 `6cb4fde0…`, with Φ for the quadratic form and the extra sentences; the final text is pinned in `records/frozen_revision_r12.txt`). The
round-1 edits do not change the mathematical content of any numbered statement or equation
(the changes are the renaming $F\to\Phi$, the Iverson-bracket definition, the
representative-sign sentence, the symmetric tangent sentence of Lemma 4.1, the χ(t,s)
convention, the direct contradiction in the O=∅ case of Lemma 5.4, the root-multiplicity
sentence of Lemma 6.2, the recovery sentence for the 4(q+1) classes in Theorem 1.1, the
reworded Remark 6.4 and Remark 8.1, the qualification of Problems 8.2–8.3 and Remark 8.4,
and the reworded Theorem 1.2 attribution — see `REVIEW_TRIAGE.md` Round 1 and `LAYER14.md`).
After round 1, rounds 2–3 made local changes to statement wording that were not put through a
second blind restatement: Lemma 5.2's last sentence was strengthened (every line not through 0
has both values), Theorem 1.4 gained the fixed-form clause, Remark 8.4 gained the point counts
and the odd-q>3 restriction, and Problem 8.2 was reworded (residues, uncertified wording);
Theorem 1.1's distinctness sentence was reworded in round 3. These statements therefore changed after the blind restatement and were not restated blind; they are
reconciled by audit only (recorded, with their sources, in `LAYER14.md`): Lemma 5.2's last
sentence was strengthened, Remark 8.4's count was corrected and the odd-q>3 restriction added,
Theorem 1.4 gained the fixed-form clause, and Problem 8.2 was reworded.

## Limits

The blind writer's "read only the blind text" is self-reported; its tool history is not
auditable here. This restatement (r1) is prose/LaTeX only (at that time no Lean object existed for this
paper).

## Stage 6 — blind Lean restatement of the formalised statements (Lean core v5, round 10)

Input: `layer13/blind_statements_lean_small.txt` (19 KB, built by `../tools/blind_md.py` from the r10 text and cut to §§1–6 definitions and statements, proofs removed; leak check: no Lean name, pin or file name). Prompt `layer13/prompt_blind_lean_argon.txt`: write Lean 4 statements `blind_1`–`blind_12` (Theorem 1.1 for `C₀`, Theorem 1.2 for `C₀`, Theorem 1.4, Lemmas 4.1, 4.2, 5.1–5.4, 6.1–6.3) with `Blind…` definitions, bodies `sorry`. Writer: `claude-fable-5-2` (one of the reviewing families; read only the text); raw reply `layer13/BLIND_LEAN_FABLE.raw.md` (20,463 chars; a first run, effort medium, hit the output limit in the definitions and was discarded: `BLIND_LEAN_FABLE_truncated.raw.md`). The file is a statement draft only and was not type-checked.

Pairing and comparison (by inspection against `lean/BD/`, commit `bf56c8ac…`; no compiled comparison file):

| blind | item | real declaration(s) | difference |
|---|---|---|---|
| blind_1 | Theorem 1.1 for `C₀`, both directions, plus "the number of such classes is `4(q+1)`" | `theorem11C0_of_weil` (from `WeilBoundSplit L`), `theorem11_only_if`, `bd_satisfies_theorem11` | REAL: the count/distinctness `|{…}|=4(q+1)` is not formalised in Lean; the class condition is encoded through an explicit parameter `x` in blind_1 against `IsCLClass` (weights) in Lean — same notion |
| blind_2 | Theorem 1.2 for `C₀`: `0<x<q²+1` and `C₀`-invariance ⇒ `2x=q²+1` | `theorem12_C0_half` | none (the parameter `x` is `Σc`) |
| blind_3 | Theorem 1.4 (a),(b) and uniqueness of the quadric | `theorem14`, `theorem14a_unique`, `theorem14a_points` | Lean is stronger: it states (a) for every `σ` with `ν(b)=η₀`; blind_3 for the one `σ` (mult. by `a₀`) as printed |
| blind_4 | Lemma 4.1: ray counts of `ℓ(s,t)`, every class-`(s,t)` pair occurs, tangent identification at `a` and `a'` | `equation4`, `nu_transversal` | REAL: the ray counts, the surjectivity and the tangent identification are not formalised in Lean (the line-sum consequence (4) is) |
| blind_5 | Lemma 4.2 (i)–(iii): `m(l,l')`, its rays/directions, `α` vs `a₀α`, at most two points per direction, the line of (iii) | `lineW`, `nu_lineVec`, `tauE`, `nu_tauE`, `tauE_map_lineW`, `sum_lineW` | REAL: the `Y(s,t)` assertion (iii) and the "at most two points per direction" sentence are not formalised; (i)–(ii) correspond to the pairing `τ` lemmas |
| blind_6 | Lemma 5.1 (i) mod-2 congruence with a constant `c₀`, (ii) two of four lines, (iii) `O⊆P₀` or `O⊆P₁` | `lemma51_i`, `four_lines`, `lemma51_ii`, `lemma51_iii` | none (Lean writes `D=k−k_{P₀}` and `n_{P₀}−x`, congruent mod 2 to `φ(s)+φ(t)+x−ρ`) |
| blind_7 | Lemma 5.2: both affine-line identities, the direction/side dependence, square and non-square on every such line | `lemma52`, `lemma52_second`, `affine_sum_depends`, `affine_line_square_nonsquare` | none (formulation of "depends only on the direction and the side" differs in wording, not content) |
| blind_8 | Lemma 5.3 for `o∈O∩P₀` and for `o∈O∩P₁` | `lemma53`, `lemma53_P1` | none |
| blind_9 | Lemma 5.4: `∃ o∈O` and all of `O` in one direction | `O_nonempty`, `O_P0_le_one`, `O_P1_le_one` (with `lemma51_iii`) | none (blind_9 asserts the conclusion directly) |
| blind_10 | Lemma 6.1: `∃ c₃∈{0,1}` with the two `𝒴`-sums | `lemma61` | none in content (Lean states it as `Σ_{v∈W∖0}(w−w_*)(νv)=0` for a paired line `W`) |
| blind_11 | Lemma 6.2: the bound `Σ_{z ns}|S(z)|² ≥ (q+1)²` **and** `S(z)≠0` for some non-square `z` | `lemma62` | REAL: Lean formalises only the non-vanishing consequence (and from the hypothesis `Weil3`, not from `WeilBoundSplit`) |
| blind_12 | Lemma 6.3: the indicators of the `𝒴` span all functions on `P(L)` | `lemma63` | equivalent modulo duality: Lean states the determination form (a `L^*`-invariant `G` with zero sums over the sets is zero), from `Weil3` |

Summary: 7 pairs agree (blind_2, 3, 6, 7, 8, 9, 10), blind_12 agrees modulo the dual form, and 4 blind statements are strictly stronger than the Lean core because the Lean core omits what §9.6 lists as not formalised (the count in blind_1, the geometric parts of Lemmas 4.1 and 4.2 in blind_4 and blind_5, the bound in blind_11). No blind statement contradicts the Lean declarations or the paper; the Lean core is weaker than the prose only in the places §9.6 names. Limits: comparison by inspection by the same agent, not by a second compiled file; the blind statement file was not type-checked; the blind writer is one of the review families.
