**Verdict: minor revision**
The mathematical proofs, computational confirmations, and Lean 4 core are sound and accurately scoped; only a couple of residual record inconsistencies and un-scrubbed host names in the auxiliary records remain.

**F1 (informational) — §§1–6, §8 (Remit A: Mathematics).**
Checked: all numbered statements (Theorems 1.1, 1.2, 1.4; Corollary 1.3; Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3; Remarks 6.4, 8.1, 8.4; Problems 8.2–8.3) and equations (1)–(5) line by line, including edge cases ($q=2, 3, 5, 9, 25$, odd squares, characteristic 3, $q \equiv 1 \pmod 4$) and arithmetic in Lemma 6.2; no issue.

**F2 (informational) — §7 (Remit B: Prose versus code).**
Checked: the descriptions in §7 against `pgm.py`, `census.py`, `parts.py`, `relaxed.py`, `identities.py`, `structure_check.py`, `jlines.py`, `yspan.py`, `bd_check.py`, `excl.py`, `gftab.c`, `gf.py`, `gft.py`, the shipped logs, `NUMBERS.md`, and `SUPPLEMENT_ERRATA.md`; all $q$-ranges, solution counts, pattern counts, and caveats match; no issue.

**F3 (minor) — Extra records: `records/lean_battery/summary.md` (Remit C & F: Verification record and host names).**
The heading of `records/lean_battery/summary.md` still reads `# Lean statement audit (jack)`. In Round 10 (Fable F13), host/account names were supposed to be scrubbed from the battery reports (and `bruen_lean_report.md` was updated to `(machine A)`), but `summary.md` was missed. This violates the house rule against machine or user names in the records. Replace `(jack)` with `(machine A)` in `records/lean_battery/summary.md`.

**F4 (minor) — Extra records: `LAYER13_BLIND.md` (Remit D: Internal statement apparatus and revision pins).**
In `LAYER13_BLIND.md`, under "Final-text reconciliation", the text still says `the final text is pinned in records/frozen_revision_r9.txt`. Other records (`STATEMENT_SHEET.md`, `LAYER14.md`, `LAYER15_CLAIMS.md`) and the paper's title block were updated to `records/frozen_revision_r11.txt`. Update the reference in `LAYER13_BLIND.md` to `records/frozen_revision_r11.txt` (and add a brief note that r10–r11 added §9.6 without changing the numbered statements of §§1–8).

**F5 (minor) — Extra records: `REVIEW_TRIAGE.md` (Remit C: Verification record).**
In the summary table at the top of `REVIEW_TRIAGE.md`, the row for `r11` has placeholder cells `(see round 11 section)`, but no Round 11 section exists in the file. Either remove the premature `r11` row or populate it once the round is recorded.

**F6 (informational) — §10, `GATE.md`, `SCOUT.md`, `LAYER15_CLAIMS.md` (Remit E: Prior art and novelty).**
Checked: all claims in §1 and §10 against the signed gate (`REFRAME`), its concordance, and the post-gate Lean addendum; attributions to `[Bcoll]`, `[BD99]`, `[GMP18]`, `[Pe91]`, and `[LN]` are accurate and properly scoped; no issue.

**F7 (informational) — Abstract, §§1–11, References (Remit F: Consistency and presentation).**
Checked: abstract word count (234 words, no citations or section numbers), British spelling, reference matching (all 19 references cited in the text and vice versa), notation consistency ($\Phi$ for quadratic forms, $\omega$ for the quadratic generator of $K/L$), and house-mandated front/back matter; no issue.

**F8 (informational) — §9.6, §11 (Remit G & H: Limits, Lean core, and interpretation gap).**
Checked: the scope of the Lean 4 formalisation (`Theorem11C0` from `WeilBoundSplit L`, `theorem12_C0_half`, `theorem14`, and the exact list of unformalised items), the non-vacuity and consistency disclosures for `WeilBoundSplit`, and the limitations in §9.5 and §11; no issue.