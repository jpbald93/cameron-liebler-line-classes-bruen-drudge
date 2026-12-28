---
paper: PaperBruenDrudge
gate_version: 1
claims_frozen_at: 2026-12-28T02:50:00Z
prior_art_started_at: 2026-12-28T02:50:00Z
prior_art_finished_at: 2026-12-28T03:10:00Z
formalization_started_at: null
decision: REFRAME
---

# GATE — A characterisation of the Bruen–Drudge Cameron–Liebler line classes by a cyclic group of order (q²+1)/2

**Input.** `cl-singer-bruen-drudge-paper.pdf` (Draft v2, 27 December 2026, 11 pp, sha256
`a20fc178…eff75` — identical to `paper/singer.pdf` inside the supplement) and
`cl-singer-bruen-drudge.zip` (66 archive entries: 59 files and 7 directories; sha256
`877c25d1…375e5`, 58 lines in `SHA256SUMS`). Fresh unpack: `supplement_unpack/`; task #61,
`AFM/PaperBruenDrudge/`.

**Timing disclosure.** Pre-formalisation gate on a paper with **no Lean core** (see "Lean
decision" below): no `.lean` file exists and none is planned, so `formalization_started_at`
is null. The claim sheet was frozen at 02:50Z (before any edit of the paper text and before the reproduction runs at 02:56Z); the verdict text was completed 03:05–03:10Z, with the concordance below recording that timing. The author's search of 26 December 2026 (§9 of the draft) was
re-run and extended on 28 December 2026 (`SCOUT.md` §0, raw responses in `scout_raw/`);
"not found" means not found in the sources searched (`SCOUT.md` §4).

**Scope.** Rows follow the numbered statements of Draft v2 in printed order (Theorem 1.1,
Theorem 1.2, Corollary 1.3, Theorem 1.4, Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3, Remark 6.4,
Remark 8.1, Problems 8.2–8.3, Remark 8.4), the classical preliminaries (P1)–(P6), the
computation record of §7 and the search record of §9.

## Claim sheet (frozen at `claims_frozen_at`)

| id | claim (with hypotheses) | Lean name (planned) | relies on |
|----|--------------------------|---------------------|-----------|
| C1 | **Theorem 1.1.** q odd, L a Cameron–Liebler line class of PG(3,q) with parameter x, 0 < x < q²+1, stabilised by a cyclic subgroup of order (q²+1)/2 of PGL(4,q). Then x = (q²+1)/2 and L is a Bruen–Drudge class or the complement of one. More precisely, the classes with 0 < x < q²+1 stabilised by C0 (the subgroup of index 2 of the order-(q²+1) subgroup C of a Singer cycle S) are exactly the 4(q+1) classes BD±(Q) and Ext(Q) ∪ T±(Q), Q in Q. | — (no Lean core) | C2, C4, C5, C6, C7–C15, C22 |
| C2 | **Theorem 1.2.** Let H ≤ S (Singer cycle) stabilise a CL line class L with parameter x. (a) If gcd(|H|, q+1) > 1 then x ∈ {0, q²+1}. (b) If gcd(|H|, q+1) = 1 then |H| divides x. Consequently C stabilises only ∅ and all lines; for 0 < x < q²+1, H ≤ C (q even) or H ≤ C0 (q odd), and a class stabilised by C0 has x = (q²+1)/2. | — (cited) | [1, Theorems 6.2 and 6.5, Corollary 6.6]; C5 |
| C3 | **Corollary 1.3.** L a CL class of PG(3,q) with 0 < x < q²+1, G its stabiliser; primitive prime divisor r of q⁴−1. (a) If r divides the order of g ∈ G, then g lies in a Singer cycle, and its order divides gcd(x, q²+1) and is coprime to q+1. (b) q even and q²+1 prime (q = 2,4,16,256): |G| is not divisible by q²+1. (c) q odd and (q²+1)/2 prime (q = 3,5,9,11,19,25,29,…): |G| is divisible by (q²+1)/2 iff L is a Bruen–Drudge class or its complement. | — | C1, C2, C6, C22 |
| C4 | **Theorem 1.4.** q odd, L with 0 < x < q²+1 stabilised by C0, weights c (χL = Mᵀc). There are a unique quadric Q ∈ Q (form F) and a sign ε with (a) c(P) − c(σP) = (ε/q) η(F(P)) for every point P; (b) L △ Lσ = Tan(Q), L ∩ Tan(Q) = T^ε(Q), Lσ ∩ Tan(Q) = T^{−ε}(Q). | — | C2, C7–C12, C22 |
| C5 | **Lemma 3.1.** ([1, Theorem 6.5]) g stabilises L and fixes every line of a line spread Σ′; r prime with r | q+1 and r dividing the length of every ⟨g⟩-orbit on points (the parenthetical "(q odd if r = 2)" of [1] is vacuous, since r | q+1 implies q odd when r = 2). Then x ∈ {0, q²+1}. | — (cited) | [1, Theorem 6.5] |
| C6 | **Lemma 3.2.** r a primitive prime divisor of q⁴−1 (exists by Zsigmondy [19]). Every g ∈ PGL(4,q) whose order is divisible by r lies in exactly one Singer cycle. For q odd every cyclic subgroup of order (q²+1)/2 of PGL(4,q) is conjugate to C0. | — | Zsigmondy [19]; standard Singer-cycle centraliser argument |
| C7 | **Lemma 4.1.** In the plane model K = F_{q⁴} ⊃ L = F_{q²} ⊃ F = F_q (ε^{q²−1} = −1, e = ε²), l, l′ ∈ L*, s = l², t = −e l′²: the line ℓ(s,t) through ⟨l⟩ and ⟨εl′⟩ meets the rays [s], [t] once and the rays [s+μt], μ a non-zero square of F, twice; every pair ([s],[t]) ∈ S0 × S1 occurs; the lines ℓ(s,t) with [s] on a direction d ∈ P0 are the tangent lines of Q_d at the two points of a ∩ Q_d. | — | C22 (P1)–(P3) |
| C8 | **Lemma 4.2.** m(l,l′) = {⟨αl + α^q εl′⟩ : α ∈ L*}: (i) a line, its point α lies on the ray [α²s + α^{2q} t] and on the direction ⟨γ⁻¹s + γt⟩, γ = α^{q−1} ∈ U; (ii) parameters α, a0α lie on the two rays of one direction, no direction carries more than two points; (iii) for s, t ∈ L* with s/t a non-square there is a line whose q+1 points lie two by two on the two rays of each of the (q+1)/2 directions of Y(s,t) = {⟨γ⁻¹s + γt⟩ : γ ∈ U}. | — | |
| C9 | **Lemma 5.1.** With φ = k mod 2, O = directions whose two rays have the same φ: (i) χ(s,t) ≡ φ(s) + φ(t) + c0 (mod 2) for a constant c0; (ii) of the four lines ℓ(s,t), ℓ(s,η0t), ℓ(η0s,t), ℓ(η0s,η0t) exactly two belong to L; (iii) O ⊆ P0 or O ⊆ P1. | — | C7, C22 |
| C10 | **Lemma 5.2.** For ([s],[t]) ∈ S0 × S1, d = ⟨s⟩, d′ = ⟨t⟩: 2 Σ_{μ∈F} u(t+μs) + w(d) = q(χ(s,t) + χ(η0s,t)), 2 Σ_{μ∈F} u(s+μt) + w(d′) = q(χ(s,t) + χ(s,η0t)); the sum of u over an affine line of L not through 0 depends only on its direction d and on the value of η ∘ a_d on the line; every such line with direction in P0 (resp. P1) contains a non-square (resp. a square) of L. | — | C7, C22 |
| C11 | **Lemma 5.3.** o ∈ O ∩ P0, [s] a ray on o: there is a sign ε_o with χ(s,t) = 1 iff η(a_o(t)) = ε_o for all [t] ∈ S1; symmetrically for P1, S0. | — | C10 |
| C12 | **Lemma 5.4.** |O| = 1. | — | C9–C11, (P4), (P5) |
| C13 | **Lemma 6.1.** There is c3 ∈ {0,1} such that for every Y ∈ 𝒴: Σ_{d∈Y} w(d) = q[o ∈ Y] if c3 = 0 and q[o ∉ Y] if c3 = 1 (𝒴 = {P0, P1} ∪ {Y(s,t)}). | — | C8, C22 |
| C14 | **Lemma 6.2.** ψ a character of L* trivial on F*, not trivial and not η_L; S(z) = Σ_{γ∈U} ψ(γ⁻¹ + γz). Then Σ_{z non-square} |S(z)|² ≥ (q+1)²; in particular S(z) ≠ 0 for some non-square z. | — | (P6) Weil bound [16, Thm 5.41] |
| C15 | **Lemma 6.3.** The indicator functions of the sets in 𝒴 span the space of all complex functions on P(L). | — | C14 |
| C16 | **Remark 6.4.** For q = 3 the bound of Lemma 6.2 is 16 and the smallest value of the sum over the characters ψ is 32; for q = 5 they are 36 and 48. | — | computation |
| C17 | **§7 computations.** Exhaustive enumeration of C0-invariant classes: all solutions q ≤ 31 (q+2 normalised), unnormalised 4(q+1) for q ≤ 19, without modular filter q ≤ 11; parts T q ≤ 29, relaxed q ≤ 9, Y-systems q = 5: 12579 normalised solutions; identities q ≤ 13 (Lemma 4.2 q ≤ 17); yspan for the 30 odd prime powers q ≤ 101 (rank q+1 for q ≤ 31); bd_check q ≤ 11; group C none for odd q ≤ 49; subgroup order 17 in PG(3,13), order 5 in PG(3,7), order 13 in PG(3,8), order 5 in PG(3,8) as listed; middle parameters x=85 (q=13), x=25 (q=7) not settled. | — (computation) | supplement `code/`, `logs/`; reproduced in `REPRO.md` |
| C18 | **Remark 8.1.** The superseded rank condition was verified by computing ranks modulo a prime for all odd prime powers q < 2000 (a spanning pair exists; for q ≤ 349 all A were tested; four A have rank q−1 modulo the primes tried at q = 169 and at q = 289); the condition is not needed in the final text. | — (computation) | `superseded/` logs |
| C19 | **Problems 8.2–8.3.** Which CL classes are stabilised by a proper subgroup of C0 (first case not covered: q = 13, r = 17, only x = 85 remains); for q even, is there a class with 0 < x < q²+1 stabilised by a non-trivial proper subgroup of C (q = 8, order 5: only x = 20, 25 and complements remain)? | — (open problems) | [2] for q = 7, x = 25 |
| C20 | **Remark 8.4.** The condition L ∩ Tan(Q) = T^ε(Q) of Theorem 1.4(b) does not force a Bruen–Drudge class or complement: exchanging the secants and external lines through a point R ∈ Q w.r.t. its tangent plane gives again a CL class with parameter (q²+1)/2 containing the same tangent lines of Q (the derivation of [13]). | — (cited) | [13] |
| C21 | **§9 search record.** Searched 26 December 2026 (local date): OpenAlex, arXiv, GitHub, Mathlib, Zenodo; "not found"; Drudge's thesis, full text of [4], Rodgers' thesis not checked; "not a claim that they are new". | — (record) | re-run in `SCOUT.md` §0 |
| C22 | **Preliminaries (P1)–(P6).** (P1) unique weights c, c(P) = (n_P − x)/(q²+q), Σ c = x; (P2) residue relation of Penttila [17]; (P3) Bruen–Drudge construction [4]: BD±(Q) = Sec(Q) ∪ T±(Q) are CL classes; (P4) Radon inversion; (P5) quadratic character sums; (P6) Weil bound [16, Thm 5.41]. | — (cited) | [5,17], [4], [16] |

## Verdicts

| id | verdict | locator | consequence |
|----|---------|---------|-------------|
| C1 | `NONE-FOUND` | SCOUT §0–2: OpenAlex (title/abstract "Cameron-Liebler" since 2024-01-01: 26 records; since 2026-06-01: 17; citing Bruen–Drudge 1999: 66; topical queries 86/59/78/93), arXiv (33 CL entries, 0 with Singer, 1 with cyclic, 3 with quadric), Zenodo (relevance: the author's records only), GitHub repositories (18: 17 author, 1 GAP enumeration), Mathlib master `b7808c32` (no Liebler/Bruen/Drudge/Singer file); [1], [2], the survey [15] read | claimed as new: the paper's main theorem; no first-ness language beyond the search record |
| C2 | `EXISTS-FULL` | [1, Theorem 6.5] (with Lemma 3.1) and [1, Theorem 6.2, Corollary 6.6]; (b) is the elementary semiregular action on the spread (proved in the paper); the author's own Draft says "Theorem 1.2 is not new" | cite [1]; never claim as new; the GATE row is satisfied by the paper's attribution |
| C3 | `EXISTS-PARTIAL` | (a), (b): consequences of C1+C2 and of Lemma 3.2 / Zsigmondy [19]; [1, Theorem 6.2] for r | x when ord_r(q)=4; (c): equivalence from C1; the corollary as a whole was not located in the sources | claim as a corollary of C1, C2; no separate priority claim; q-lists are elementary (Fermat-type primes) |
| C4 | `NONE-FOUND` | SCOUT §0–2; not in [1], [2], [15] | claimed as new (the paper's second theorem) |
| C5 | `EXISTS-FULL` | [1, Theorem 6.5] (the omission of the parenthetical "(q odd if r = 2)" is vacuous: r | q+1 implies q odd when r = 2) | cite [1]; state the parenthetical (or note it vacuous) |
| C6 | `NONE-FOUND` | standard group theory (Singer-cycle centraliser; Zsigmondy [19]); no earlier statement of this exact lemma located; Bamberg–Penttila [3] is about overgroups of Sylow subgroups | state as an elementary lemma; no first-ness claim |
| C7 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C8 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C9 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C10 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C11 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C12 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C13 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C14 | `NONE-FOUND` | new application of the classical Weil bound [16, Theorem 5.41] (EXISTS-FULL for the bound itself, C22) | state the bound as quoted from [16]; claim the application |
| C15 | `NONE-FOUND` | SCOUT §0–2 | claimed as new lemma |
| C16 | `NONE-FOUND` | computed in `yspan.py`; reproduced here (`REPRO.md`) | state as computation |
| C17 | `NONE-FOUND` | computation record; fresh reproduction on two independent machines (`REPRO.md`, `NUMBERS.md`) and an independent re-implementation (`REPRO.md` §4) | claim the computations only for the stated q-ranges; report the unsettled runs as not settled; note the missing q = 3,7,9 lines of `full.log` (errata; re-run INFEASIBLE) |
| C18 | `NONE-FOUND` | `superseded/logs/`; reproduction of the q ≤ 61 slice (`REPRO.md`); the q < 2000 logs read | state as superseded computation and open; no claim in the theorems |
| C19 | `NONE-FOUND` | open problems; [2, Theorem 1.1] settles q = 7, x = 25 with non-trivial stabiliser | state as problems; cite [2] |
| C20 | `EXISTS-FULL` | [13] (derivation of CL classes); [15, §5.1.2] derived Bruen–Drudge families | cite [13]; the remark only points to it |
| C21 | `NONE-FOUND` | re-run 28 December 2026: SCOUT §0 (counts above); Drudge's thesis and the full text of [4] still not read (paywall / library site); the survey [15] and the author's [1], [2] read | replace the search record by the re-run, with the updated counts and coverage limits |
| C22 | `EXISTS-FULL` | (P1) classical [5,17] (weights, row-space criterion); (P2) [17] (residue relation); (P3) [4] Bruen–Drudge; (P4) Radon inversion (classical); (P5) quadratic character sums (classical); (P6) [16, Theorem 5.41] | cite all; the paper proves none of them; the Bruen–Drudge classes themselves are [4], not this paper's |

## Decision: REFRAME

Four rows are `EXISTS-FULL` and are cited, not claimed: C2 (Theorem 1.2, from [1];
reassessed `EXISTS-PARTIAL` in the concordance below), C5 (Lemma 3.1 = [1, Theorem 6.5]),
C20 (Remark 8.4, the derivation of [13]) and C22 (the classical inputs: weights, residue
relation, Bruen–Drudge construction [4], Radon inversion, quadratic character sums, Weil's
bound [16]). Corollary 1.3 is `EXISTS-PARTIAL` (a new
corollary of C1+C2 and of standard Singer-cycle facts; the corollary as a whole was not
located). The paper's claims are the `NONE-FOUND` rows: Theorem 1.1 (C1), Theorem 1.4 (C4),
Lemmas 3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3 (C6–C15), Remark 6.4 (C16), the computations (C17,
C18), the problems (C19) and the search record (C21). The author's Draft already says
"Theorem 1.2 is not new", credits the Bruen–Drudge classes to [4] and states "this is not
a claim that they are new"; the house-format paper keeps exactly that scope.

## Framing decisions (applied in the house-format paper)

1. **Cited, not claimed.** Theorem 1.2 and Lemma 3.1 are attributed to [1] (Theorems 6.2,
   6.5, Corollary 6.6); the Bruen–Drudge construction (P3) and the derived-class example of
   Remark 8.4 to [4] and [13]; the classical character-sum inputs (P4)–(P6) to [16] and to
   the standard literature.
2. **What is new.** The house paper's "what is new" sentence names only the `NONE-FOUND`
   rows: Theorems 1.1 and 1.4, the lemmas of §§4–6, and the computations of §7. Corollary
   1.3 is stated as a corollary of [1] and Theorem 1.1 without a priority claim. No
   first-ness language beyond the search record.
3. **Lemma 3.1.** State it as [1, Theorem 6.5] with the parenthetical or with a note that
   it is vacuous for r | q+1 (a Layer-14 repristination of the source wording; content
   unchanged).
4. **Theorem 1.2 attribution.** The citation "[1, Theorems 6.2 and 6.5, Corollary 6.6]"
   is kept for the ingredients that are [1]'s; the proof of (b) in the paper is the
   elementary orbit argument. In Layer 14 the sources are matched statement by statement.
5. **§7 computations.** Claims are restricted to the q-ranges actually run; the runs that
   were not settled (`x = 85` for q = 13, `x = 25` for q = 7; `x = 20, 25` for the order-5
   subgroup in PG(3,8)) are reported as not settled. The shipped `full.log` lacks q = 3, 7, 9
   although §7 says "odd q ≤ 49"; the re-run adds them (all INFEASIBLE) and
   `SUPPLEMENT_ERRATA.md` records the gap.
6. **Search record.** §9 is replaced by the re-run of 28 December 2026 (`SCOUT.md` §0) with
   the counts of that day; the coverage limits (Drudge's thesis, full text of [4], Rodgers'
   thesis; MathSciNet/zbMATH not searched; unindexed manuscripts) are carried in §10.
7. **Computations and Lean.** No Lean core (see PAPER §9.6): the statements are prose
   theorems with a finite computational confirmation; the proofs use finite-field algebra,
   projective geometry and character sums with no self-contained arithmetic core whose
   formalisation would be proportionate. Every number is reproduced from the fresh unpack
   and the central enumeration is independently re-implemented.
8. **No machine names.** The paper says "computationally checked" / "re-run on two
   independent machines"; the deposit records use "machine A" and "machine B".


## Concordance (added 28 December 2026, after review round 1; amended after rounds 2–4)

- **Amendments to the sheet as deposited.** The sheet shown above is the working frozen sheet:
  after the 03:10Z freeze the wording of C18 (rank q−1 modulo the primes tried), the C17
  locator and the Decision parenthetical for C2 were amended; all such changes are described
  in this concordance and the verdict column is kept as signed except that C2 is read as
  `EXISTS-PARTIAL` here.

- **Timing.** The claim sheet and the verdicts were drawn from the searches completed at
  03:05Z; the claim sheet was frozen at 02:50Z and the reproduction runs started at 02:56Z,
  in parallel with the last searches; the gate text was written 03:05–03:10Z, before any edit
  of the paper text. Locator cells of C17, C18 and of framing decision 5 cite the reproduction
  records (`REPRO.md`, `NUMBERS.md`) which were written after the freeze; the verdicts
  themselves rest on the search of `SCOUT.md` §0 and on the frozen claim sheet, not on the
  signs of the later reproduction. The frozen claim-sheet row C17 already named `REPRO.md` in
  its relies-on cell (written 03:05–03:10Z from the plan of the reproduction). The frozen
  wording of the verdict column is kept as signed.
- **C2 (Theorem 1.2) reassessed: `EXISTS-PARTIAL`.** [Bcoll] contains Theorem 6.5 (= the
  paper's Lemma 3.1), and for a single element of prime order Theorem 6.2 (ord_r(q)=4 ⇒
  r | x) and Corollary 6.6 (involution). The statement for an arbitrary subgroup H (part
  (b), |H| divides x) is the elementary orbit argument of §3 (for prime order it overlaps
  [Bcoll, Theorem 6.2]); it is not a verbatim statement of [Bcoll]. The paper's §1 and §10
  were reworded: part (a) cited to [Bcoll, Theorem 6.5], part (b) proved in §3. The frozen
  verdict column above is unchanged; this concordance supersedes it for C2.
- **C17 wording.** The number of the distinct point-orbit patterns (`parts.py`) is not the
  number of line orbits; `logs/full.log` lacks q=3,7,9 (re-run INFEASIBLE, see
  `SUPPLEMENT_ERRATA.md`); the re-run settled the q=7, x=25, rho=5 exclusion run
  (INFEASIBLE, 2410 s, consistent with [B25]).

## Post-gate addendum: Lean core (28 December 2026)

The gate above was signed on a no-Lean reading of the paper (front matter `formalization_started_at: null`); sentences above that describe the paper as having no Lean core (the timing disclosure, framing decision 7) are superseded by this addendum. The Lean library was supplied by the author at 18:46Z on 28 December 2026, after the gate; the date the development itself began is not recorded here. After the hand-back the author supplied the Lean library `bruen-drudge-lean-v5.zip` (sha256 `6ab44bb5448015995cd1c0e7d06d9188cb86c9825b109227e44fea56cf8fc4cd`, 36 files: 26 modules `BD/*.lean`, `BD.lean`, `Check.lean`, `check/`, `SHA256SUMS`, `lakefile.toml`, `lean-toolchain`, `README.md`) at 18:46Z and asked for it to be reviewed, added if it works, and for the layers to be re-run. The `lean/` tree of the deposit is that zip plus `gate.sh`, `tests/tamper.sh`, `BD/Bridge.lean` (layer 10) and `lake-manifest.json`, pinned at commit `bf56c8ac2af7cd3719df75c95535323c49e001f3`.

This addendum does not alter the signed claim sheet, its verdicts or the decision. A Lean core is not prior art: the rows and their verdicts stand, and the "Lean name (planned)" column stays as signed. The rows that now have a Lean counterpart (all in the field model of §4) are:

- C1 Theorem 1.1 — for `C₀` only: `theorem11C0_of_weil` (from the explicit hypothesis `WeilBoundSplit L`), `theorem11_only_if` (from `Weil3`), and the "if" part `bd_satisfies_theorem11`; the general form (arbitrary cyclic subgroup) is not formalised (Lemma 3.2).
- C2 Theorem 1.2 — for `C₀` only: `theorem12_C0`, `theorem12_C0_half` (plus `gcd_sq_add_one_odd`, `gcd_sq_add_one_even`, `eq_half_of_dvd`); the general subgroup `H` is not formalised.
- C4 Theorem 1.4 — `theorem14` (`theorem14a`, `theorem14a_points`, `theorem14a_unique`).
- C7 Lemma 4.1 — partial: `equation4`, `equation4_symm`, `nu_transversal`; the identification of the `ℓ(s,t)` as tangents of `Q_d` is not formalised.
- C8 Lemma 4.2 — partial: the lines `lineW` with `nu_lineVec`, `tauE`, `nu_tauE`, `tauE_map_lineW`, `sum_lineW`; the `Y(s,t)` form is not formalised.
- C9 Lemma 5.1 — `lemma51_i`, `lemma51_ii` (via `four_lines`), `lemma51_iii`.
- C10 Lemma 5.2 — `lemma52`, `lemma52_second`, `affine_sum_depends`, `affine_line_square_nonsquare`, `card_nonsquares_L`.
- C11 Lemma 5.3 — `lemma53`, `lemma53_P1`.
- C12 Lemma 5.4 — `O_nonempty`, `O_P0_le_one`, `O_P1_le_one` (with `lemma51_iii`).
- C13 Lemma 6.1 — `lemma61`.
- C14 Lemma 6.2 — `lemma62`, in the weaker form `S(z) ≠ 0` for some non-square `z`, from `Weil3`.
- C15 Lemma 6.3 — `lemma63`, from `Weil3`.
- C22 the preliminaries — (P1)–(P5) formalised (`weights_unique`, `weight_formula`, `penttila`, `residue_congr`, `bd_isCLClass`, `isometry_orbits`, `radon_inversion`, `sum_eta_affine`, …); (P6) is the hypothesis `WeilBoundSplit L` (via `weil3_of_weilBoundSplit`), not proved.

Not formalised: C3 Corollary 1.3, C5 Lemma 3.1, C6 Lemma 3.2, C16 Remark 6.4, C17 the §7 computations, C18 Remark 8.1, C19 Problems 8.2–8.3, C20 Remark 8.4, C21 the search record. `STATEMENT_SHEET.md` carries the per-statement Lean column, `LAYER14.md` the declaration-by-declaration audit, `LAYER13_BLIND.md` stage 6 the blind Lean restatement.
