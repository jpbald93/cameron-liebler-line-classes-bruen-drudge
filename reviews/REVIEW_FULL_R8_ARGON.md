**Verdict: accept**
The mathematical proofs, computational confirmations, verification records, and prior-art scoping are sound, complete, and consistent across the manuscript and all accompanying records.

1. **F1 (informational) — §§1–11 and accompanying records.**
   - **(A) Mathematics:** Checked all numbered statements (Theorems 1.1, 1.2, 1.4, Corollary 1.3, Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3, Remarks 6.4, 8.1, 8.4, Problems 8.2–8.3) and equations (1)–(5) line by line, including edge cases ($q=2, 3, 5, 9, 25$, odd squares, $\mathrm{char}(F)=3$); no issue.
   - **(B) Prose versus code:** Checked §7 against all shipped programs (`pgm.py`, `census.py`, `parts.py`, `relaxed.py`, `identities.py`, `structure_check.py`, `jlines.py`, `yspan.py`, `bd_check.py`, `excl.py`, `gftab.c`, `gf.py`, `gft.py`), logs, and `SUPPLEMENT_ERRATA.md`; no issue.
   - **(C) Verification record:** Checked §9 against `REPRO.md`, `NUMBERS.md`, `compare_logs.py`, `run_suite.sh`, `indep_bd.py`, `negctl.py`, `yspan_exact_small.py`, and their output logs; no issue.
   - **(D) Numbers and internal statement apparatus:** Built inventories of all 20 numbered statements, equations (1)–(5), and sections/subsections; verified all cross-references and numerical values against `STATEMENT_SHEET.md`, `LAYER13_BLIND.md`, `LAYER14.md`, `LAYER15_CLAIMS.md`, and `NUMBERS.md`; no issue.
   - **(E) Prior art and novelty:** Checked §1 and §10 against `GATE.md` and `SCOUT.md`; all attributions, `EXISTS-FULL`/`EXISTS-PARTIAL`/`NONE-FOUND` classifications, and search records are accurately scoped; no issue.
   - **(F) Consistency and presentation:** Checked abstract (214 words, no citations), bibliography (all 19 references cited in the text and vice versa), notation, British spelling, and house formatting rules; no issue.
   - **(G) Limits and interpretation gap:** Checked §9.5, §9.6, and §11; all solver, formalisation, and peer-review limitations are stated plainly; no issue.
   - **(H) Other defects:** None found; no issue.