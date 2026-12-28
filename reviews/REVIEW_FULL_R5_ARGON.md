**Verdict: accept** — The proofs in Sections 3–6 are complete and sound, and all prose, computational claims, and verification records in revision r5 are accurate and internally consistent.

**F1 (informational) — (A) Mathematics.** Checked: all 20 numbered statements (Theorems 1.1, 1.2, Corollary 1.3, Theorem 1.4, Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3, Remarks 6.4, 8.1, 8.4, Problems 8.2–8.3), equations (1)–(5), and the preliminaries (P1)–(P6) line by line, including the round-4 corrections to the proofs of Lemmas 4.1 and 5.2, the sign derivation in Remark 8.1, and the residue analysis in Problem 8.2; no issue.

**F2 (informational) — (B) Prose versus code.** Checked: the descriptions in Section 7 against `pgm.py`, `census.py`, `parts.py`, `relaxed.py`, `identities.py`, `structure_check.py`, `jlines.py`, `yspan.py`, `bd_check.py`, `excl.py`, `gftab.c`, `gf.py`, `gft.py`, the shipped logs, and `SUPPLEMENT_ERRATA.md`; no issue.

**F3 (informational) — (C) Verification record.** Checked: Section 9 against `REPRO.md`, `NUMBERS.md`, `compare_logs.py`, `run_suite.sh`, `indep_bd.py`, `negctl.py`, `negctl.log`, and the machine A and B comparison outputs; no issue.

**F4 (informational) — (D) Numbers and internal statement apparatus.** Checked: the inventory of 20 numbered statements, equations (1)–(5), sections 1–11, and subsections 9.1–9.6 across the paper, `STATEMENT_SHEET.md`, `LAYER13_BLIND.md`, `LAYER14.md`, `LAYER15_CLAIMS.md`, and `NUMBERS.md`; all cross-references resolve and all numerical values match; no issue.

**F5 (informational) — (E) Prior art and novelty.** Checked: Section 1 and Section 10 against `GATE.md`, `SCOUT.md`, and `LAYER15_CLAIMS.md`; all claims and attributions are properly scoped; no issue.

**F6 (informational) — (F) Consistency and presentation.** Checked: abstract (215 words, citation-free), bibliography (all 19 entries cited in the text and vice versa), British spelling, absence of machine/host names, notation consistency, and house-format compliance; no issue.

**F7 (informational) — (G) Limits and interpretation gap.** Checked: Section 9.5, Section 9.6, and Section 11; the scope of the prose proofs, the uncertified solver outputs, the absence of a Lean formalisation, and the preprint status of [Bcoll] and [B25] are all stated plainly; no issue.

**F8 (informational) — (H) Other.** Checked: no further mathematical, logical, or referencing issues found.