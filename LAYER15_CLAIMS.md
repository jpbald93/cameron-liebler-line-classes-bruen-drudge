# LAYER15 — claim by claim against the signed prior-art gate

Text audited: `PAPER.md` (revisions r1–r4; final text hash in `records/frozen_revision_r12.txt`; the row-by-row reconciliation is at the end of this file).
Signed gate: `GATE.md` (frozen 2026-12-28T02:50Z, decision REFRAME, 22 rows), search evidence
`SCOUT.md`, `scout_raw/`.

| # | claim or statement of the paper | gate verdict (row, source) | what the paper may say — and does say |
|---|---|---|---|
| 1 | Theorem 1.1 (characterisation; 4(q+1) classes stabilised by C0) | `NONE-FOUND` (C1): SCOUT §0–2 (OpenAlex 26/17/66, arXiv 33, Zenodo author-only, GitHub 18, Mathlib `b7808c32` no file); [Bcoll], [B25], [Ih24] read | claimed as new; §1 "What is claimed here — none of it located in the sources of §10 — is Theorem 1.1, Theorem 1.4, the lemmas of §§4–6, Remark 6.4, and the computations of §7"; §10 "What is claimed here and not located in the sources checked is Theorem 1.1, Theorem 1.4, the lemmas of §§4–6, Remark 6.4 and the computations of §7. No priority is claimed beyond this search record; in particular 'not found' is not a claim that a statement is new." ✓ |
| 2 | Theorem 1.2 and its consequences | `EXISTS-PARTIAL` (C2, concordance in `GATE.md`): part (a) `EXISTS-FULL` via [Bcoll, Theorem 6.5]; part (b) elementary (proved in §3, overlaps [Bcoll, Theorem 6.2] for prime order); the odd-q involution consequence is part (a) with r=2 ([Bcoll, Corollary 6.6]); the even-q case follows from (b) | §1: "Part (a) of Theorem 1.2 is an application of [Bcoll, Theorem 6.5] through Lemma 3.1; for odd q the consequence for C is [Bcoll, Corollary 6.6] (part (a) with r=2), and for even q it follows from part (b); part (b) is the elementary spread-orbit argument of §3 (for an element of prime order it overlaps [Bcoll, Theorem 6.2])."; §10 describes the signed rows and then the concordance ✓ |
| 3 | Corollary 1.3 | `EXISTS-PARTIAL` (C3): new corollary of [Bcoll] and Theorem 1.1; Singer-cycle facts from Lemma 3.2, Zsigmondy [Zs]; [Bcoll, Theorem 6.2] | "Corollary 1.3 is a corollary of [Bcoll] and Theorem 1.1"; §10 lists it `EXISTS-PARTIAL`; no separate priority claim ✓ |
| 4 | Theorem 1.4 | `NONE-FOUND` (C4) | claimed as new (Theorem 1.4); §10 ✓ |
| 5 | Lemma 3.1 | `EXISTS-FULL` (C5): [Bcoll, Theorem 6.5] | "**Lemma 3.1** ([Bcoll, Theorem 6.5])", the vacuous parenthetical noted; §10 lists it `EXISTS-FULL`, cited ✓ |
| 6 | Lemma 3.2 | `NONE-FOUND` (C6): elementary (Singer-cycle centraliser, Zsigmondy) | stated as an elementary lemma; §1 "Lemma 3.2 is an elementary group-theoretic lemma and is not claimed as a contribution" ✓ |
| 7 | Lemmas 4.1, 4.2 | `NONE-FOUND` (C7, C8) | claimed among "the lemmas of §§4–6" (what is new) ✓ |
| 8 | Lemmas 5.1–5.4 | `NONE-FOUND` (C9–C12) | claimed ✓ |
| 9 | Lemmas 6.1–6.3 | `NONE-FOUND` (C13–C15) | claimed ✓ (Lemma 6.2: the Weil bound itself is [LN, Theorem 5.41] (`EXISTS-FULL` C22) and is quoted; §10 lists Lemma 6.2 `NONE-FOUND` for the application) ✓ |
| 10 | Remark 6.4 | `NONE-FOUND` (C16), computed | stated as computation; the numbers 16, 32, 36, 48 are reproduced from `yspan.py` ✓ |
| 11 | §7 computations | `NONE-FOUND` (C17): reproduced here (`REPRO.md`, `NUMBERS.md`) | §7 states the computations for the stated q-ranges; §9.2 reports the reproduction; §11 limits the scope; not-settled runs reported as not settled ✓ |
| 12 | Remark 8.1 (superseded rank condition) | `NONE-FOUND` (C18) | stated as superseded computation of a first version, open; `superseded/` logs; §10 lists it ✓ |
| 13 | Problems 8.2–8.3 | `NONE-FOUND` (C19) | stated as problems; [B25] cited for q=7, x=25 ✓ |
| 14 | Remark 8.4 (derived classes) | `EXISTS-FULL` (C20): [GMP18]; [Ih24, §5.1.2] | "(the derivation of [GMP18])"; §10 lists it `EXISTS-FULL`, cited ✓ |
| 15 | §10 search record | `NONE-FOUND` (C21): SCOUT §0 (28 Dec 2026) | replaced by the 28 December 2026 record with counts 26, 17, 66, 86, 194, 59, 78, 93, 135, 476; seven web queries; coverage limits in §10 and §11 ✓ |
| 16 | Preliminaries (P1)–(P6), eqs. (1)–(3) | `EXISTS-FULL` (C22): [CL82; Pe91], [BD99], [LN, Theorem 5.41], classical | cited; §10 lists the preliminaries as `EXISTS-FULL`, cited, not claimed ✓ |
| 17 | §1 framing: known classes with (q²+1)/2 ("Further classes with parameter (q²+1)/2 are constructed in [GMP18; CP19a; CP19b]") | `EXISTS-FULL` / cited ([GMP18], [CP19a], [CP19b], [Ih24]) | sentence cites the three papers; no claim about them ✓ |
| 18 | §9 verification, §11 limits, §9.6 Lean core | records; gate rows C17–C22 and the post-gate Lean addendum | §9.6 states the Lean core's coverage and its hypotheses (`WeilBoundSplit L`); §11 lists what is not claimed and what is not formalised; §9.5 the un-run checks ✓ |

## "What is new" sentence against the gate

The paper's sentence in §1 reads: "What is claimed here — none of it located in the sources
of §10 — is Theorem 1.1, Theorem 1.4, the lemmas of §§4–6, Remark 6.4, and the computations
of §7; §10 records the prior-art gate." It names the gate's `NONE-FOUND` rows for the
claimed contributions (C1, C4, C7–C16, C17) and omits the rows that are not claims of
contribution: Lemma 3.2 (C6, elementary, explicitly not claimed), the superseded
computation (C18), the problems (C19), and the search record (C21) — all `NONE-FOUND` but
not "new results"; Corollary 1.3 (C3, `EXISTS-PARTIAL`, stated as a corollary); Theorem 1.2
(now C2 `EXISTS-PARTIAL`: part (a) [Bcoll, Theorem 6.5], part (b) elementary), Lemma 3.1
(C5), Remark 8.4 (C20), the preliminaries (C22) (`EXISTS-FULL`, cited). §10 says: "What is
claimed here and not located in the sources checked is Theorem 1.1, Theorem 1.4, the lemmas
of §§4–6, Remark 6.4 and the computations of §7. No priority is claimed beyond this search
record; in particular 'not found' is not a claim that a statement is new."

## Concordance notes (after review rounds 1–2)

- C2 (Theorem 1.2) is read as `EXISTS-PARTIAL` (GATE concordance): part (a) is [Bcoll, Theorem 6.5]; the involution consequence is part (a) with r=2 (the content of [Bcoll, Corollary 6.6]); part (b) for an arbitrary subgroup H is the elementary argument of §3 (overlaps [Bcoll, Theorem 6.2] for prime order). The paper's §1 and §10 use this wording.
- Lemma 3.2 (C6) is `NONE-FOUND` but elementary and is not claimed as a contribution; §10 lists it in the `NONE-FOUND` row and says so.
- Lemma 6.2 (C14): the Weil bound itself is the classical input of C22 and is quoted; the application is `NONE-FOUND`.
- Remark 8.4 (C20): the point-count argument added in round 1 was corrected in round 2 (n_P=(2q²+q−1)/2 on Q\{R}; the q=3 exception); the attribution to [GMP18] remains.

## Coverage limits carried from the gate

OpenAlex indexing lags; paywalled 2025–2026 issues seen through indexing only; MathSciNet
and zbMATH not queried; Drudge's thesis [Dr98], the full text of [BD99] and Rodgers' thesis
not read; GitHub code search not available without authentication; Zenodo API only; the
author's [Bcoll], [B25] are not peer reviewed; unindexed or private manuscripts cannot be
excluded. "NONE-FOUND" is a statement about the sources searched (`SCOUT.md` §4), not an
absolute negative.

## Final-text reconciliation (after the review rounds)

Final text pinned in `records/frozen_revision_r12.txt`. Changes of claim wording after r1,
all inside the gate's verdicts:

- §1: "What is claimed here — none of it located in the sources of §10 — is Theorem 1.1,
  Theorem 1.4, the lemmas of §§4–6, Remark 6.4, and the computations of §7" (was "What is new
  in this paper is …"); the intermediate wording "Theorem 1.2 is only partly new …" was
  replaced in r6–r7 by: "Part (a) of Theorem 1.2 is an application of [Bcoll, Theorem 6.5]
  through Lemma 3.1; for odd q the consequence for C is [Bcoll, Corollary 6.6] (part (a) with
  r=2), and for even q it follows from part (b); part (b) is the elementary spread-orbit
  argument of §3 (for an element of prime order it overlaps [Bcoll, Theorem 6.2])."
- §10: the `NONE-FOUND` list now includes Lemma 3.2 (elementary, not claimed); Theorem 1.2
  sits under `EXISTS-PARTIAL`; the final sentences read "What is claimed here and not located
  in the sources checked is Theorem 1.1, Theorem 1.4, the lemmas of §§4–6, Remark 6.4 and
  the computations of §7. No priority is claimed beyond this search record; in particular
  'not found' is not a claim that a statement is new."
- §10 search record: counts 26, 17, 66, 86, 194, 59, 78, 93, 135, 476; seven web queries;
  qualified "not found in the records inspected" also in the abstract.
- §9.1 / §11: cited inputs taken from [Bcoll] (full text) and [LN, Theorem 5.41] (as quoted),
  [BD99] through its abstract and the survey; limits updated for q=7 x=25 and q=13/8.
- Lower rows (attribution of Remark 8.4 to [GMP18], Corollary 1.3 as corollary) unchanged;
  Remark 8.4 now also gives a direct point-count proof for odd q>3.

