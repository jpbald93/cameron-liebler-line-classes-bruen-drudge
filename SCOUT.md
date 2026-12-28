# SCOUT — prior-art search for PaperBruenDrudge

Paper: *A characterisation of the Bruen–Drudge Cameron–Liebler line classes by a cyclic
group of order (q²+1)/2* (author's Draft v2, 27 December 2026). Task #61, `AFM/PaperBruenDrudge/`.

- Date of this search: **28 December 2026** (UTC).
- Tools: OpenAlex API (`api.openalex.org/works`), arXiv API (`export.arxiv.org/api/query`),
  Zenodo API (`zenodo.org/api/records`), GitHub repository search API, GitHub tree API for
  Mathlib, general web search (several queries).
- Classification enum: `EXISTS-FULL` / `EXISTS-PARTIAL` / `NONE-FOUND` (same as the gate).
- **Timing disclosure: before any formalisation and before the paper text was edited.** No
  `.lean` file exists and none is planned (no Lean core at gate time, see `GATE.md` and its post-gate Lean addendum); the gate is
  `GATE.md` (frozen 2026-12-28T02:50Z). The search does not rest on the author's search of
  26 December 2026: it was re-run and extended here; raw responses are in `scout_raw/`.
- The author's own search (Draft v2 §9, and `notes/NOTES.md` of the supplement) recorded:
  OpenAlex title/abstract "Cameron-Liebler" since 2024: 23 records the first session, 15
  since June 2026 the second; a search with Singer cycle / cyclic group / elliptic quadric:
  2; works citing Bruen–Drudge [4]: 66; arXiv: about 25 records (three web queries); GitHub
  20 records (two web searches); Mathlib commit 4d615969 (26 Dec 2026) six terms, no file;
  Zenodo 16 records (all the author's), "Bruen-Drudge": no record. Not checked there:
  Drudge's thesis, the full text of [4], Rodgers' thesis, talks, unpublished computations.

## §0 Dated log (28 December 2026 UTC)

1. **OpenAlex, title/abstract "Cameron-Liebler" since 2024-01-01** —
   `filter=title_and_abstract.search:cameron-liebler,from_publication_date:2024-01-01`:
   **26 records**, all titles read (`scout_raw/oa_cl_2024.json`, summary
   `scout_raw/search_summary.txt`). They are: the known CL literature of 2024–2026
   (D'haeseleer–Meagher–Panta 2024; De Beule–Mannaert–Storme 2024; Kiermaier–Mannaert–
   Wassermann 2024; Ihringer 2024; Ihringer–Rodgers 2025; De Boeck–D'haeseleer–Rodgers 2025;
   De Boeck–Mannaert–Storme 2026; the Ihringer survey 2026), 16 Zenodo records of J. Bald
   (the author's own December 2026 preprints), two non-mathematical name collisions
   (Frembs 2026 quantum contextuality, Maes et al. 2024). None treats the invariance of CL
   line classes under a subgroup of a Singer cycle or characterises the Bruen–Drudge
   classes. (The author's 26 December count was 23; 3 new author records appeared after.)
2. **OpenAlex, since 2026-06-01**: **17 records** — 16 Zenodo records of the author (December
   2026 preprints) and one non-mathematical collision (Frembs, quantum contextuality).
   (Author's 26 December count: 15.)
3. **OpenAlex, works citing Bruen–Drudge 1999** (`filter=cites:W2055915542`; the record
   W2055915542 is A. A. Bruen, K. Drudge, *The construction of Cameron–Liebler line classes
   in PG(3,q)*, Finite Fields Appl. 5 (1999) 35–45, doi:10.1006/ffta.1998.0239):
   **66 records**, all titles read (`scout_raw/oa_cites_bd.json`). They include Cossidente–
   Pavese (2017, 2018, 2019), Gavrilyuk–Matkin(–Penttila/Mogilnykh), Feng–Momihara–Xiang,
   Feng–Momihara–Rodgers–Xiang–Zou, De Beule–Metsch–Rodgers, the author's 2026 preprints,
   and general CL literature. None is a characterisation of the Bruen–Drudge classes by a
   group.
4. **OpenAlex topical queries** (`search=…`, first 25 hits read where inspected;
   `scout_raw/oa_cl_*.json`): "cameron-liebler singer" 86 (top hits: Feng–Momihara 2021;
   Zou 2020; the author's 2026 papers; "Norms of lines and two-intersection sets invariant
   under the Singer subgroup of order q−√q+1" — different subgroup, two-intersection sets;
   Momihara–Xiang on cyclic arcs; Bamberg–Penttila "Overgroups of cyclic Sylow subgroups of
   linear groups" 2008); "cameron-liebler cyclic" 194; "cameron-liebler elliptic quadric"
   59; "bruen drudge" / "bruen-drudge" 78; "cameron-liebler characterisation" 135 and
   "characterization" 476; "cameron-liebler subgroup cyclic" 93. No hit states the
   results of Theorems 1.1 or 1.4.
5. **arXiv API** (`export.arxiv.org/api/query`):
   - `all:"Cameron-Liebler"`: **33 entries** (2012–2026), all titles read: the classical
     literature, the survey arXiv:2411.16288v2 (2024-11-25), and one 2026 entry on quantum
     contextuality; no entry of the author is among them.
   - `all:"Bruen-Drudge" OR all:"Bruen Drudge"`: **0**.
   - `all:"Cameron-Liebler" AND all:Singer`: **0**.
   - `all:"Cameron-Liebler" AND all:cyclic`: **1** (Rodgers, *Cameron–Liebler line classes*,
     arXiv:2006.16352 — the group of order q²+q+1).
   - `all:"Cameron-Liebler" AND all:quadric`: **3** (Klein quadric Q⁺(5,q) sets of
     generators 2025; tight sets of hyperbolic quadrics 2019; new family of tight sets in
     Q⁺(5,q) 2014).
6. **Zenodo API** (`zenodo.org/api/records?q=…`, page size 25, first pages read):
   "Cameron-Liebler" relevance: the CL records found (first 40 hits) are the author's Zenodo
   series (December 2026) plus unrelated hits from the tokenised search (total 13,840
   including "Cameron", "Liebler" as separate names); "Bruen-Drudge" (114 hits) and
   "Bruen Drudge" (121 hits) are tokenised noise; no record has "Bruen-Drudge" in its
   title; the records on the topic among them are the author's [2] (25580394, its text
   matches) and the unrelated "Blocking sets ... Bruen ..." Lean paper. The Zenodo search
   page itself (browser) was not used (API used instead; title-field syntax `title:(…)`
   returned 0 on this API, recorded as a limitation). No non-author record found on a
   characterisation of Bruen–Drudge classes.
7. **GitHub repositories** (`api.github.com/search/repositories?q=…`):
   "Cameron-Liebler": **18 repositories** — 17 of `jpbald93` (the author's paper
   repositories) and `DanPalmarin/CLsetEnumeration` (GAP program enumerating CL sets).
   "Bruen-Drudge": **0**. Code search on github.com is unavailable without authentication;
   repository names and descriptions were searched instead (the author's web search of 26
   Dec 2026 returned 20 records, only the author's repositories).
8. **Mathlib**: GitHub tree API of `leanprover-community/mathlib4` master (`b7808c32…`,
   28 Dec 2026), 9,598 files: file paths containing "Liebler", "Bruen", "Drudge", "Singer",
   "Quadric" (case-insensitive): **0**. The author's check at commit 4d615969 (26 Dec 2026)
   had six terms, no file. No `.lean` formalisation of Cameron–Liebler classes exists to
   my knowledge.
9. **General web search** (7 queries): "Cameron-Liebler" "Singer cycle" subgroup
   characterization Bruen-Drudge; Bruen-Drudge Cameron-Liebler elliptic quadric
   characterization automorphism group PG(3,q); Cameron-Liebler line classes invariant under
   cyclic subgroup Singer cycle order (q^2+1)/2 PG(3,q); "Cameron-Liebler" "Singer group"
   OR "subgroup of a Singer" line classes PG(3,q); "Cameron-Liebler line classes"
   "Bruen-Drudge" "unique" OR "only" OR "characterization" parameter (q^2+1)/2;
   "Bruen-Drudge" Cameron-Liebler "automorphism group" OR "stabilizer" OR "stabiliser"
   O-(4,q) classification; site:github.com leanprover-community mathlib "Singer cycle" OR
   "Cameron-Liebler". Hits: the classical papers (Bruen–Drudge, Cossidente–Pavese,
   Gavrilyuk–Matkin–Penttila, the survey, De Beule's talks); the stabiliser of a
   Bruen–Drudge class is a subgroup of index 2 of PΓO⁻(4,q) (Gavrilyuk–Matkin–Penttila,
   arXiv:1609.03774); none states a characterisation by a cyclic group of order
   (q²+1)/2 or by any Singer-cycle subgroup.
10. **Sources read in detail** (not only abstracts): [1] = J. Bald, *Collineations of
    Cameron–Liebler line classes of PG(3,q), with a Lean 4 arithmetic core*
    (Zenodo 10.5281/zenodo.25496740; workspace `AFM/PaperCLPG3Q/PAPER.md`), §6 and
    Theorem 1.3 verbatim (Theorem 6.2, Theorem 6.5, Corollary 6.6); [2] = J. Bald,
    *Cameron–Liebler line classes of PG(3,7) with parameter 25 and a non-trivial
    stabiliser, with a Lean 4 core* (Zenodo 10.5281/zenodo.25580393; workspace
    `AFM/PaperPG37X25/PAPER.md`), Abstract, §1, Theorem 1.1; the survey [15] =
    F. Ihringer, *A survey of Cameron–Liebler sets and low degree Boolean functions in
    Grassmann graphs*, arXiv:2411.16288v2, §5.1.1–§5.1.8 and §5.2 (table of known families
    and classification results); the abstract of arXiv:1609.03774 (Gavrilyuk–Matkin–
    Penttila).

## §1 Verdict rows (one per claim of the gate)

The claim sheet and the verdicts are the tables of `GATE.md` (22 rows C1–C22). Summary:

| row | claim | verdict | main source |
|---|---|---|---|
| C1 | Theorem 1.1: C0-invariant classes with 0<x<q²+1 are exactly the 4(q+1) Bruen–Drudge classes and complements | `NONE-FOUND` | search §0.1–0.10 |
| C2 | Theorem 1.2: H ≤ S with gcd(|H|,q+1)>1 gives x ∈ {0,q²+1}; else |H| | x | `EXISTS-FULL` → superseded by the GATE concordance: `EXISTS-PARTIAL` (part (a) [1, Theorem 6.5]; part (b) elementary, proved in §3; cf. [1, Theorem 6.2, Corollary 6.6]) | [1, Theorem 6.5, Theorem 6.2, Corollary 6.6] |
| C3 | Corollary 1.3: consequences for primitive-prime-divisor elements; q²+1 prime (q even); (q²+1)/2 prime (q odd) | `EXISTS-PARTIAL` | C1+C2, Lemma 3.2, [1, Theorem 6.2] |
| C4 | Theorem 1.4: unique special quadric Q and sign ε; c(P)−c(σP) = (ε/q)η(F(P)); L △ Lσ = Tan(Q) | `NONE-FOUND` | search §0.1–0.10 |
| C5 | Lemma 3.1 = [1, Theorem 6.5] | `EXISTS-FULL` | [1, Theorem 6.5] |
| C6 | Lemma 3.2: primitive prime divisor elements lie in a unique Singer cycle; subgroups of order (q²+1)/2 conjugate to C0 | `NONE-FOUND` | Zsigmondy [19]; standard Singer-cycle centraliser |
| C7–C15 | Lemmas 4.1–4.2, 5.1–5.4, 6.1–6.3 | `NONE-FOUND` | search §0.1–0.10 |
| C16 | Remark 6.4 (q=3: 16, 32; q=5: 36, 48) | `NONE-FOUND` | computation |
| C17 | §7 computations | `NONE-FOUND` | reproduced here |
| C18 | Remark 8.1 (superseded rank condition) | `NONE-FOUND` | `superseded/` logs; reproduction |
| C19 | Problems 8.2–8.3 | `NONE-FOUND` | open problems; [2] for q=7, x=25 |
| C20 | Remark 8.4 (derived classes of [13] keep the tangent lines) | `EXISTS-FULL` | [13]; [15, §5.1.2] |
| C21 | §9 search record | `NONE-FOUND` | this search |
| C22 | Preliminaries (P1)–(P6) | `EXISTS-FULL` | [5,17], [4], [16, Theorem 5.41], classical |

## §2 Sources read in detail

- **[1] (J. Bald, Collineations of CL line classes of PG(3,q), Zenodo 25496740; the
  workspace copy `AFM/PaperCLPG3Q/PAPER.md`).** Read: §1.1 (Theorem 1.3), §6 in full.
  - Theorem 6.2: *g ∈ PGL(4,q) prime order r ∤ q(q−1), d = ord_r(q) = 4 ⇒ r | x and
    r | q²+1−x.*
  - Theorem 6.5: *g stabilises L and fixes every line of a line spread S, r | q+1 a prime
    dividing the length of every ⟨g⟩-orbit on points (q odd if r = 2) ⇒ x ∈ {0, q²+1}.*
  - Corollary 6.6: *odd q, a fixed-point-free involution of PGL(4,q) stabilises only classes
    with x ∈ {0, q²+1}.*
  - Theorem 1.3 collects Theorems 6.2–6.5, 5.2 and Corollary 6.6.
  - This is the source of the paper's Theorem 1.2 and Lemma 3.1; the paper states
    "Part (a) of Theorem 1.2 is an application of [Bcoll, Theorem 6.5] through Lemma 3.1; ... part (b) is the elementary spread-orbit argument of §3" (final §1 wording).
- **[2] (J. Bald, PG(3,7) x = 25 with a non-trivial stabiliser, Zenodo 25580393; workspace
  `AFM/PaperPG37X25/PAPER.md`).** Read: Abstract, §1.1. Theorem 1.1 (computer-assisted):
  a CL line class of PG(3,7) with parameter 25 whose stabiliser in PGL(4,7) is not trivial
  is equivalent to one of the six classes BD, D, CP and their duals. This settles the
  q = 7, x = 25 sentence of the paper (middle parameter).
- **[15] (Ihringer survey, arXiv:2411.16288v2).** Read: §5.1.1–§5.1.8 (table of known
  families with their groups: Bruen–Drudge O⁻(4,q); derived BD families; Cossidente–Pavese
  PGL(2,q) for q ≡ 1 mod 4; Govaerts–Penttila; Gavrilyuk–Metsch; affine families;
  Rodgers' sporadic (27,336) and (32,495)) and §5.2 (classification results: q ∈ {2,3,4,5}
  complete; n large theorem). No characterisation of the Bruen–Drudge classes by a group
  and no statement on subgroups of a Singer cycle of order q²+1 or (q²+1)/2.
- **Gavrilyuk–Matkin–Penttila, Derivation of CL line classes (arXiv:1609.03774).** Abstract
  and the sentence on the stabiliser PΓO⁻(4,q); the derivation is the source of Remark 8.4.
- **Not read in full:** Bruen–Drudge [4] (paywalled; the survey §5.1.1 description of
  BD±(Q) read), Drudge's thesis [9] (library site access failed on 26 Dec; not retried),
  Rodgers' thesis, talks, unpublished computations.

## §3 Published mathematics (not formalisation)

- A. A. Bruen, K. Drudge, *The construction of Cameron–Liebler line classes in PG(3,q)*,
  Finite Fields Appl. 5 (1999) 35–45: the BD±(Q) classes with x = (q²+1)/2, q odd.
- P. J. Cameron, R. A. Liebler (1982); T. Penttila (1991): equivalences and the residue
  relation.
- A. L. Gavrilyuk, K. Metsch (2014): the modular equality x(x−1)/2 + n(n−x) ≡ 0 (mod q+1).
- A. L. Gavrilyuk, I. Matkin, T. Penttila (2018): derivation of CL classes.
- A. Cossidente, F. Pavese (2018, 2019): new families with x = (q²+1)/2, PGL(2,q) for
  q ≡ 1 (mod 4); sporadic examples for q = 13, 25, 41 (Pavese, via the survey).
- J. Bamberg, T. Penttila (2008): overgroups of cyclic Sylow subgroups of linear groups
  (context for Singer-cycle subgroups; not this statement).
- J. De Beule, J. Demeyer, K. Metsch, M. Rodgers (2016); T. Feng, K. Momihara, Q. Xiang
  (2015); T. Feng, K. Momihara, M. Rodgers, Q. Xiang, H. Zou (2021); M. Rodgers (2013):
  other families and the q²+q+1 group.
- R. Lidl, H. Niederreiter (1997): character sums and Weil's bound (Theorem 5.41).
- K. Zsigmondy (1892): primitive prime divisors.

## §4 Gaps of this search

- OpenAlex indexing lags and covers only indexed works; paywalled 2025–2026 journal issues
  were seen through indexing (titles/abstracts) only; MathSciNet and zbMATH were not
  queried; Google Scholar was not used (its API is not accessible here).
- Drudge's PhD thesis (1998, University of Western Ontario), the full text of [4]
  (Bruen–Drudge 1999), Rodgers' PhD thesis, unpublished notes and talks were not read.
- GitHub code search (without authentication) was not run; only repository names and
  descriptions; Zenodo's full search page was not used (API only; tokenised).
- The author's [1], [2] are December 2026 Zenodo preprints, not peer reviewed; they are
  the author's own work and are cited as such.
- A search cannot prove absence: "NONE-FOUND" is relative to the sources searched.

## §5 What the paper may claim and may not

May claim as new (`NONE-FOUND` rows that are contributions): Theorem 1.1, Theorem 1.4,
Lemmas 4.1–4.2, 5.1–5.4, 6.1–6.3, Remark 6.4, the computations of §7 (for the stated
q-ranges; unsettled runs reported as unsettled). Lemma 3.2 (C6) is `NONE-FOUND` but
elementary and is not claimed as a contribution; Remark 8.1 (superseded computation),
Problems 8.2–8.3 (questions) and the search record (C21) are `NONE-FOUND` rows that are not
novelty claims.
May state only as corollaries / citations: Corollary 1.3 (from [1] and Theorem 1.1;
`EXISTS-PARTIAL`); Theorem 1.2 (part (a) [1, Theorem 6.5]; odd q involution consequence
[1, Corollary 6.6]; part (b) elementary; `EXISTS-PARTIAL` in the GATE concordance) and
Lemma 3.1 (from [1]); the Bruen–Drudge classes and the derivation example (from [4], [13]);
the classical inputs (P1)–(P6) (from [5,17], [4], [16]).
May not claim: first-ness of Theorem 1.2, of Lemma 3.1, of the BD construction, of the
derived classes; any statement that the characterisation was already proved in [1] or in this
paper; any absolute novelty sentence beyond the search record.

Relation to [BP08] (Bamberg–Penttila, overgroups of cyclic Sylow subgroups of linear
groups): it concerns overgroups of Sylow subgroups, not stabilisers of CL classes by
Singer-cycle subgroups; no statement of Theorems 1.1/1.4 was found there.
