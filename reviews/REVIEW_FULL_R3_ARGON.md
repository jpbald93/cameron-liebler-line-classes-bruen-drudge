**Verdict: accept**
The mathematical proofs, computational confirmations, verification records, and prior-art attributions are complete, accurate, and fully reconciled after the previous two rounds of revision.

**F1 (informational) — §§1–8 (Remit A: Mathematics).**
Checked: all numbered statements (Theorems 1.1, 1.2, 1.4, Corollary 1.3, Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3, Remarks 6.4, 8.1, 8.4, Problems 8.2–8.3) and equations (1)–(5), including edge cases ($q=2, 3, 5, 9, 25$, odd squares, characteristic 3) and the corrected point counts in Remark 8.4; no issue.

**F2 (informational) — §7 (Remit B: Prose versus code).**
Checked: §7 descriptions and numerical values against `pgm.py`, `census.py`, `parts.py`, `relaxed.py`, `identities.py`, `structure_check.py`, `jlines.py`, `yspan.py`, `bd_check.py`, `excl.py`, `gftab.c`, `gf.py`, `gft.py`, the shipped logs, `NUMBERS.md`, and `SUPPLEMENT_ERRATA.md`; no issue.

**F3 (informational) — §9 (Remit C: Verification record).**
Checked: §9.1–§9.6 against `REPRO.md`, `NUMBERS.md`, `compare_logs.py`, `run_suite.sh`, `indep_bd.py`, `negctl.py`, and the machine A/B comparison logs; no issue.

**F4 (minor) — Extra records (`LAYER14.md`, `LAYER15_CLAIMS.md`, `REVIEW_TRIAGE.md`) and front matter (Remit D: Numbers and internal statement apparatus).**
The front matter of the paper still pins the text to `records/frozen_revision_r1.txt`, `LAYER14.md` and `LAYER15_CLAIMS.md` state in their headers that they audit `frozen revision r1` and leave a placeholder `(To be appended at the final revision; see REVIEW_TRIAGE.md for the round-by-round edits.)` under `## Final-text reconciliation`, and `REVIEW_TRIAGE.md` leaves `(filled on dispatch)` in the r3 row. In `LAYER15_CLAIMS.md` row 2, the quoted sentence from §1 is the r2 wording rather than the current r3 wording (`Theorem 1.2 is only partly new: part (a) is [Bcoll, Theorem 6.5] through Lemma 3.1; the consequence for C follows from part (a) applied to the involution \sigma...`). This does not affect the paper itself, whose internal numbering, cross-references, and numbers match `STATEMENT_SHEET.md` and `NUMBERS.md`. At final deposit freeze, update the text pin to the final revision hash, replace the reconciliation placeholders in `LAYER14.md` and `LAYER15_CLAIMS.md` (and update the quote in `LAYER15_CLAIMS.md` row 2), and fill in the r3 completion timestamps in `REVIEW_TRIAGE.md`.

**F5 (informational) — §1, §10 (Remit E: Prior art and novelty).**
Checked: §1 and §10 attributions, "what is new" scope, Theorem 1.2 concordance (`EXISTS-PARTIAL`), and search counts against `GATE.md` and `SCOUT.md`; no issue.

**F6 (informational) — All sections (Remit F: Consistency and presentation).**
Checked: abstract (215 words, no citations, no section references), bibliography cross-references (all 19 items cited in the text and vice versa), notation ($\Phi$, $\omega$, $\lambda$, $v$), British spelling, no machine names, and canonical AI disclosure paragraph; no issue.

**F7 (informational) — §9.5, §9.6, §11 (Remit G: Limits and interpretation gap).**
Checked: scope of prose proofs vs finite confirmations, absence of Lean formalisation, uncertified CP-SAT runs, unsettled middle-parameter cases, and non-peer-reviewed status of companion preprints; no issue.

**F8 (informational) — All sections (Remit H: Other defects).**
Checked: logical flow and referencing throughout; no issue.