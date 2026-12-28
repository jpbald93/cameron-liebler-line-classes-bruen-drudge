# Bruen–Drudge classes and the cyclic group of order (q²+1)/2: a Lean 4 library

Lean 4 + Mathlib (`v4.25.0`) formalisation accompanying Josh Bald, *A characterisation of the
Bruen–Drudge Cameron–Liebler classes by a cyclic group of order (q²+1)/2* (28 December 2026).
The library adds the finite-geometry preliminaries and the `O⁻(4,q)` orbit/transitivity
machinery that Mathlib does not have. It proves **Theorem 1.1 for `C₀` in both directions**: the
classes with `0 < x < q²+1` stabilised by `C₀` are exactly the `4(q+1)` classes `BD^±(Q)` and
`Ext(Q) ∪ T^±(Q)`. The "only if" part assumes Weil's bound (P6), which Mathlib lacks; it is an
explicit hypothesis (`WeilBoundSplit`), in the form stated in the paper.

`lake exe cache get && lake build && lake env lean Check.lean`

The build has 0 `sorry` and 0 axioms of our own. `Check.lean` prints the axioms of 101 main
results; each uses only `propext`, `Classical.choice` and `Quot.sound`. The library has 27 files,
about 7,600 lines and 280 theorems. `check/field_model_check.py` is an independent brute-force
check of the field-model statements for q = 3, 5, 7 (about 6 s; it includes a negative control).

## Setting

* `F` is a finite field of odd characteristic, with `q = |F|`.
* A point of `PG(n,q)` is an element of `ℙ F V` (Mathlib's `Projectivization`), where `V` is a
  finite `F`-space. A line is a 2-dimensional subspace `W`, and the points of `W` are `ptsOn W`.
* A **Cameron–Liebler line class** is a set `L` of lines whose characteristic vector lies in the
  row space of the point–line incidence matrix (`IsCLClass`). In other words, there are
  rational weights `c` on the points with `∑_{P ∈ ℓ} c(P) = [ℓ ∈ L]` for every line `ℓ`, as in
  (P1) of the paper.
* **Field model (§4).** Here `F ⊂ L` with `|L| = q²`, and `e ∈ L` is a non-square. The field
  `K = L(ω)`, `ω² = e`, is represented as `L × L`. In this model:
  * the norm to `L` is `ν(l, l') = l² − e l'²` (equation (3));
  * multiplication is `mulK`;
  * a non-zero `F`-linear `a : L → F` gives `Φ_a = a ∘ ν` (`phiA`), whose zero set is the quadric
    `Q_d` with `d = ker a`;
  * `C₀` is the set of multiplications by `b` with `ν(b) ∈ (F*)²` (`C0Invariant`).

## What is formalised (paper statement ↦ Lean name)

| Paper | Lean |
|---|---|
| (P1) weights exist, are unique, are constant on stabiliser orbits, and `c(P) = (n_P − x)/(q²+q)` | `weights_unique`, `clWeight_unique`, `clWeight_invariant`, `weight_formula`, `sum_nP` |
| (P2) Penttila's relation `n_P + m_π = x + (q+1)·#{ℓ ∈ L : P ∈ ℓ ⊂ π}`; all `n_P` are congruent mod `q+1`; `x` is an integer | `penttila`, `lines_in_plane`, `residue_congr`, `x_int`, `kdiff` |
| (P3) secant / tangent / external lines and the values of `η ∘ Φ` on them | `line_types`, `card_ptsOn_line` |
| (P3) **`BD^ε(Q)` and `Ext(Q) ∪ T^{−ε}(Q)` are Cameron–Liebler classes**, with weights `½·1_Q + ε/(2q)·η∘Φ` | `bd_isCLClass`, `bd_isCLClass_weights`, `bd_compl_isCLClass`, `bd_compl_iff` (for every quadric with no line, in any dimension) |
| (P3) the `O⁻(4,q)` transitivity | see below |
| (P4) Radon inversion on `AG(2,q)` | `radon_identity`, `radon_inversion` |
| (P5) quadratic character sums | `sum_eta_affine`, `sum_eta_mul_affine`, `sum_eta_sq_sub`, `sum_eta_quadratic`, `sum_eta_binary`, `card_binary_zeros`, `eta_binary_tangent` |
| §4 `Q_d` is an elliptic quadric (it contains no line), `\|Q_d\| = q²+1`, `∑_P η(Φ_a(P)) = 0` | `phiA_noLine`, `card_quadric`, `sum_eta_phiA` |
| §4 the BD weights sum to `(q²+1)/2` | `bdWeight_total` |
| §4 `C₀`-orbits are rays and `C`-orbits are directions (the quadrics) | `C0_orbit_iff`, `C_orbit_iff`, `mem_quadric_iff_direction` |
| §4 the classes `BD^±(Q_d)` and complements are `C₀`-invariant | `bd_classes_C0`, `bdSet_map_iff`, `isSqSimilitude_mulK` |
| §4 weights of a `C₀`-invariant class are constant on rays; Lemma 4.1 (`ν = s + λ²t` on `ℓ(s,t)`); **equation (4)** in point form | `weight_const_on_rays`, `nu_transversal`, `equation4`, `equation4_symm` |
| §5 **Lemma 5.1(i)**, point form: `χ(ℓ(l,l')) ≡ D⟨l⟩ + D⟨ωl'⟩ + c₀ (mod 2)` | `lemma51_i` |
| §5 **Lemma 5.1(ii)**: of `ℓ(s,t), ℓ(s,η₀t), ℓ(η₀s,t), ℓ(η₀s,η₀t)` exactly two lie in `L` | `four_lines`, `lemma51_ii` (via `Cray`, `sum_Cray`, `two_sum_Cray`) |
| §5 **Lemma 5.1(iii)**: `O ⊆ P₀` or `O ⊆ P₁` (point form) | `lemma51_iii` |
| §5 **Lemma 5.2**: both identities; the `u`-sum over an affine line depends only on its direction and on `η∘a_d`; every affine line not through `0` contains a square and a non-square of `L` | `lemma52`, `lemma52_second`, `affine_sum_depends`, `affine_line_square_nonsquare`, `card_nonsquares_L` |
| §5 **Lemma 5.3**: for `o ∈ O ∩ P₀` there is `ε_o` with `ℓ(s,t) ∈ L ⟺ η(a_o(t)) = ε_o`; the same for `o ∈ O ∩ P₁` | `lemma53`, `lemma53_P1` |
| §5 **Lemma 5.4**: `\|O\| = 1` (`O` is non-empty; it has at most one direction in `P₀` and at most one in `P₁`; with Lemma 5.1(iii) it is a single direction) | `O_nonempty`, `O_P0_le_one`, `O_P1_le_one`, `lemma51_iii` (via `affine_sum_of_O_empty`, `card_eta_prod`, `chi_sum_one`) |
| §5 **equation (5)**: for `O = {o}` there is `ε = ±1` with `u(y) − u(η₀y) = ε η(a_o(y))` for all `y ∈ L` (both cases `o ∈ P₀` and `o ∈ P₁`) | `equation5`, `equation5_P1` (via `affine_sum_notO`, `exists_form_vanishing`, Radon inversion) |
| §5 **Theorem 1.4(a)**: there are a non-zero `a` (the special quadric `Q = {a ∘ ν = 0}`) and `ε = ±1` with `c(P) − c(σP) = (ε/q) η(Φ_a(P))` for every point `P` and every `σ` = multiplication by `b` with `ν(b) = η₀`; `Q` is unique | `theorem14a`, `theorem14a_points`, `theorem14a_unique` |
| §5 **Theorem 1.4(b)**: `L △ L^σ = Tan(Q)` and `L ∩ Tan(Q) = T^ε(Q)` | `lineSum_of_points` (`χ_L(W) − χ_L(σW) = (ε/q) ∑_{P∈W} η(Φ(P))`), `tangents_of_lineSum`, `mem_image_sigma_iff` (`σ² ∈ C₀`) |
| §5 **Theorem 1.4** as stated in the paper (hypothesis `0 < x < q²+1`, parts (a) and (b) with the same `Q`, `ε`) | `theorem14` |
| Theorem 1.2, arithmetic: `gcd(q²+1, q+1) = 2` or `1`; a multiple of `(q²+1)/2` in `(0, q²+1)` | `gcd_sq_add_one_odd`, `gcd_sq_add_one_even`, `eq_half_of_dvd` |
| **Theorem 1.2 for `C₀`**: a `C₀`-invariant class has `x ∈ {0, (q²+1)/2, q²+1}`; if it contains a line and misses a line, then `x = (q²+1)/2` | `x_eq_half_mul`, `theorem12_C0`, `no_line_of_x_zero`, `theorem12_C0_half` (via the ray counts `card_ray`, `axis_exists`, `axis_unique`) |
| **Theorem 1.1, "if" part**: the `4(q+1)` classes are `C₀`-invariant CL classes with `0 < x < q²+1` | `bd_satisfies_theorem11` |
| §4 **Lemma 4.2**: the lines `b · m(l,l')`, `α ↦ b·(α l, α^q l')`, with `ν = ν(b)(l² α² − e l'² α^{2q})`; the pairing `α ↦ a₀ α` is induced by `τ = b ∘ diag(a₀, a₀^q) ∘ b⁻¹` with `ν(τv) = η₀ ν(v)`, `τ² = η₀` | `lineW`, `nu_lineVec`, `finrank_lineW`, `tauE`, `nu_tauE`, `tauE_tauE`, `tauE_map_lineW`, `sum_lineW` |
| §6 **Lemma 6.1**: for a line paired by `τ`, `η∘Φ_a` sums to `0`, `\|W ∩ Q\| ∈ {0, 2}`, `χ_L(W) ≡ n_{P₀} − x + #{η(Φ_a) = ε} (mod 2)`, hence `∑_{v ∈ W∖0} (w − w_*)(ν v) = 0` with `c₃ = n_{P₀} − x + (q+1)/2` | `etaSum_zero_of_tau`, `card_singOn_of_tau`, `two_card_eps`, `line_parity`, `lemma61`, `ortho_alpha` |
| §6 **Lemma 6.2** (from (P6)): for `ψ` trivial on `F*` with `ψ² ≠ 1`, `S(z) = ∑_α ψ(α² + α^{2q} z) ≠ 0` for some non-square `z` | `lemma62` (via `inner_eq`, `inner_ne_re`, `sum_mulChar_ratio`, `card_eq_pairs`, `fixed_mem_F`) |
| §6 **Lemma 6.3**: a direction function with zero sums over the sets of `𝒴` and their multiples vanishes (characters of `L*`, Fourier inversion) | `lemma63` (via `ghat_mul_sum`, `inversion`, `sum_mulChar_eq_zero`) |
| (P6) in the paper's form implies the three-character bound used in Lemma 6.2 | `weil3_of_weilBoundSplit` (via `exists_generator`, `poly3_roots`) |
| **Theorem 1.1, "only if" part, for `C₀`**: a `C₀`-invariant CL class that contains a line and misses a line is `BD^ε(Q_d)` or `Ext(Q_d) ∪ T^{−ε}(Q_d)` | `theorem11_only_if` (assuming `Weil3`), `theorem11C0_of_weil` (proves the statement `Theorem11C0` from `WeilBoundSplit`) |
| non-vacuity (q = 3: a `C₀`-invariant class of `PG(3,3)` with weight sum 5) | `NonVacuity.bd_PG33` |

**`O⁻(4,q)` machinery** (`BD/Orthogonal.lean`). It is proved for any quadratic form in odd
characteristic and any dimension; for `PG(3,q)` it covers elliptic quadrics. It uses
reflections, not Witt's theorem, which Mathlib lacks.

* `refl`, `refl_isometry`: reflections are isometries.
* `exists_isometry_singular`, `polar_ne_zero_of_noLine`: on a quadric without lines, any two
  singular points are exchanged by a reflection, so `O(Φ)` is transitive on `Q`.
* `exists_isometry_of_eq`: `O(Φ)` is transitive on the vectors of each non-zero value.
* `isometry_orbits`: on points, `O(Φ)` has exactly three orbits, namely `Q`, `{η∘Φ = 1}` and
  `{η∘Φ = −1}`.
* `tangentCount_const`: the number of tangents of each sign through a point is the same at all
  points of `Q`.

## Assumed, or not formalised

* **(P6) Weil's bound is assumed.** Mathlib has no Weil bound. It is the explicit hypothesis
  `WeilBoundSplit L` (Lidl–Niederreiter, Theorem 5.41, for polynomials that split) of
  `theorem11C0_of_weil`. `weil3_of_weilBoundSplit` derives from it the one case used (three
  distinct linear factors, three non-trivial characters), `Weil3`, which is a hypothesis of
  `lemma62`, `lemma63` and `theorem11_only_if`. Nothing else in the library assumes (P6).
* **The general form of Theorem 1.1** (any cyclic subgroup of order `(q²+1)/2` of `PGL(4,q)`).
  It reduces to `C₀` by Lemma 3.2 (conjugacy in `PGL(4,q)`, Zsigmondy's theorem), which is not
  formalised. Theorem 1.1 is proved for `C₀`, in the explicit model `K = L × L` with
  `ν(l, l') = l² − e l'²`; the identification of this model with `F_{q⁴}` is not formalised.
* **Theorem 1.2 for a general subgroup `H` of a Singer cycle** (Lemma 3.1, from [Bcoll]). Only
  the case `H = C₀` is formalised, by a different argument: ray counting instead of spread orbits.
* Lemma 3.2 (Singer centralisers, Zsigmondy) and Corollary 1.3.
* Parts of Lemmas 4.1 and 4.2 that the formal proof does not use: the identification of the lines
  `ℓ(s,t)` as the tangents of `Q_d`, and Lemma 4.2(ii)–(iii) in the language of the sets
  `Y(s,t)` of directions. The formal Lemma 6.1 works with the lines `b · m(l,l')` and the pairing
  `τ` directly, and gets `|W ∩ Q| ≤ 2` from `line_types`.
* The computations of §7.

## Files

| File | Contents |
|---|---|
| `CharSums` | (P5) and binary forms |
| `Quadric` | points and lines, fibre sums, line types |
| `Orthogonal` | `O(Φ)` machinery |
| `BruenDrudge` | CL classes, Bruen–Drudge, (P4) |
| `Similitude` | similitudes preserve the BD sets |
| `Weights` | (P1) uniqueness |
| `Residue`, `ResidueInt` | (P1) formula and (P2) |
| `FieldModel` | §4 model, no line in `Q_d` |
| `C0` | `C₀`-invariance |
| `Count` | `\|Q_d\|`, `∑η`, weight sum |
| `Orbits` | rays and directions |
| `Theorem11` | Theorem 1.1 "if" part; (P6) and the "only if" statement |
| `Equation4` | equation (4) |
| `Parity` | Lemma 5.1(i) |
| `Rays` | Theorem 1.2 for `C₀` |
| `FourLines` | Lemma 5.1(ii), (iii), Lemma 5.2 first identity |
| `Lemma52` | Lemma 5.2 (rest) and Lemma 5.3 |
| `Lemma54` | Lemma 5.4 |
| `Theorem14` | equation (5), Theorem 1.4 (a) and (b) |
| `Lines` | the lines of Lemma 4.2 and the pairing `τ` |
| `Lemma61` | Lemma 6.1 |
| `Lemma62` | Lemma 6.2 |
| `Lemma63` | Lemma 6.3 |
| `Weil` | (P6) implies the bound used in Lemma 6.2 |
| `Theorem11Proof` | Theorem 1.1, "only if" part |
| `NonVacuity` | `q = 3` instance |

## AI assistance

The Lean proofs and the check script were written with an AI assistant (Claude), under the
author's direction. Every theorem listed here is checked by the Lean kernel. The README records
exactly what is and is not formalised.
