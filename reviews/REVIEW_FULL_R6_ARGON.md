**Verdict: accept**
The mathematical statements and prose proofs are complete and correct, the computational supplement and independent verification records match the claims in the text, and all prior-art and formatting requirements are satisfied.

1. **F1 (informational) — §§1–6, §8 (Category A: Mathematics).** Checked: all numbered statements (Theorems 1.1, 1.2, 1.4, Corollary 1.3, Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3, Remarks 6.4, 8.1, 8.4, Problems 8.2–8.3) and equations (1)–(5), including line-by-line proofs, character-sum identities, Weil-bound arithmetic, Radon inversion, and edge cases ($q=2,3,5,9,25$, odd squares); no issue.

2. **F2 (informational) — §7 (Category B: Prose versus code).** Checked: the descriptions in §7 against `pgm.py`, `census.py`, `parts.py`, `relaxed.py`, `identities.py`, `structure_check.py`, `jlines.py`, `yspan.py`, `bd_check.py`, `excl.py`, `gftab.c`, `gf.py`, `gft.py`, the shipped logs, and `SUPPLEMENT_ERRATA.md` (including the $q=3,7,9$ re-runs for `full.log`, the `parts.py` classification of spread lines into `Y`, and the uncertified CP-SAT status of the $q=7, x=25, \rho=5$ exclusion run); no issue.

3. **F3 (informational) — §9 (Category C: Verification record).** Checked: §9.1–§9.6 against `REPRO.md`, `NUMBERS.md`, `indep_bd.py` (and its prime-$q$ logs for $q=3,5,7$), `negctl.py`/`negctl.log`, `compare_logs.py`, `run_suite.sh`, and `yspan_exact_small.py`; no issue.

4. **F4 (informational) — All sections (Category D: Numbers and internal statement apparatus).** Checked: the inventory of 20 numbered statements, equations (1)–(5), sections §§1–11, subsections §9.1–§9.6, all internal cross-references, `STATEMENT_SHEET.md`, `LAYER13_BLIND.md`, `LAYER14.md`, and `NUMBERS.md`; no issue.

5. **F5 (informational) — §1, §10 (Category E: Prior art and novelty).** Checked: the scoping of claims in §1 and §10 against `GATE.md` (and its concordance), `SCOUT.md`, and `LAYER15_CLAIMS.md`, including the attribution of Theorem 1.2 and Lemma 3.1 to `[Bcoll]`; no issue.

6. **F6 (informational) — All sections (Category F: Consistency and presentation).** Checked: abstract length (217 words) and absence of citations/section references in the abstract, bidirectional bibliography matching (all 19 references cited in the text), British spelling, absence of machine/host names, notation consistency ($\Phi$ for quadratic forms, $\omega$ for the quadratic extension generator, $\vartheta$ and $B$ in Remark 8.1), and the house-mandated header and AI disclosure block; no issue.

7. **F7 (informational) — §9.6, §11 (Category G: Limits and interpretation gap).** Checked: explicit disclosures regarding the absence of a Lean formalisation, the role of finite computations as confirmations rather than proofs, the lack of solver certificates, the unsettled middle-parameter runs, and the unrefereed status of companion preprints; no issue.

8. **F8 (informational) — All sections (Category H: Other).** Checked: overall logical flow and referencing across the manuscript and verification records; no issue.