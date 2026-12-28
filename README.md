# PaperBruenDrudge deposit

*A characterisation of the Bruen–Drudge Cameron–Liebler line classes by a cyclic group of
order (q²+1)/2, with a Lean 4 core* (house format of the author's manuscript of 27 December
2026; final text pinned in `records/frozen_revision_r12.txt`; prior-art gate 22 rows, decision
REFRAME; Lean core `lean/` pinned at commit `bf56c8ac2af7cd3719df75c95535323c49e001f3`).

* `PAPER.md`, `paper.pdf`, `paper.tex` — the paper (with §9.6 the Lean core) and its LaTeX source.
* `GATE.md`, `SCOUT.md`, `scout_raw/` — the stage-0 prior-art gate (22 claim rows, REFRAME,
  with a concordance and a post-gate addendum for the Lean core) and the dated search log with
  raw API responses.
* `lean/` — the Lean 4 project `bruenDrudge` (library `BD`, Lean 4.25.0, Mathlib v4.25.0):
  26 modules, the layer-10 bridge module `BD/Bridge.lean`, `Check.lean`, `gate.sh` (101 + 49
  REQUIRED declarations), `tests/tamper.sh` (8 planted defects), `lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`. Build with `lake build BD`; check with `bash gate.sh`
  and `bash tests/tamper.sh`; kernel axioms with `lake env lean Check.lean`.
* `records/lean_gate/`, `records/lean_battery/` — the gate log and the layers 1–9 battery report
  on the pinned commit (host path scrubbed); `records/lean_statements.txt` (source extract) and
  `records/lean_statements_full.txt` (`#check @` output, all binders).
* `STATEMENT_SHEET.md` — the numbered statements, their status (prose / cited / computation /
  Lean) and the Lean declarations; the not-formalised list; the gate's not-formalised remainder.
* `REPRO.md`, `records/repro/` — reproduction record: checksums, the two-machine comparison
  reports (`machine_a_compare.txt`, `machine_b_compare.txt`), logs of both machines
  (`machine_a/`, `machine_b/`), the independent re-implementation (`independent/indep_bd.py`,
  q=3,5,7), negative controls (`negctl.py`, `negctl.log`), the exact character-sum check
  (`yspan_exact_small.py`), the reproduction driver `run_suite.sh`, the comparator
  `compare_logs.py`.
* `NUMBERS.md` — provenance of the numbers in the paper.
* `LAYER13_BLIND.md`, `layer13/` — blind restatement (independent model) and its reconciliation;
  stage 6 is the blind Lean restatement of the formalised statements.
* `LAYER14.md`, `LAYER15_CLAIMS.md` — restatement audit (with a declaration-by-declaration audit
  of the Lean core) and claim-by-claim table from the gate, with final-text reconciliations.
* `REVIEW_TRIAGE.md`, `reviews/` — four automated reviewer families (three vendor families),
  all with the same full remit, dispatched concurrently on frozen revisions r1–r11; reports,
  prompts, logs and the disposition of every finding.
* `SUPPLEMENT_ERRATA.md` — corrections and notes on the author's verbatim supplement.
* `supplement/` — the author's zip as received (sha256 `877c25d1…`), its PDF, and an unpacked copy.
* `scripts/` — the house format checker and build script, and the gate checker.
* `namecheck.py`, `verify.sh`, `PIN.md` — anchor checks (including the Lean declaration names
  against `lean/`), the self-check, and the pins.

Verify from a fresh unpack of this deposit:

```
sha256sum -c SHA256SUMS
python3 namecheck.py
python3 scripts/check_paper_format.py PAPER.md --final --pdf paper.pdf --canonical AI_USAGE_STATEMENT.md --lean-tree lean
bash verify.sh
```

Re-run the reproduction comparisons (with the unpacked supplement at
`supplement/cl-singer-bruen-drudge/`):

```
python3 records/repro/compare_logs.py supplement/cl-singer-bruen-drudge/logs records/repro/machine_a A
python3 records/repro/compare_logs.py supplement/cl-singer-bruen-drudge/logs records/repro/machine_b B
```

Both print `ALL_STAGES_PASS`. The independent re-implementation and the controls need numpy,
sympy and scipy and an unpacked supplement (see `REPRO.md` §3–§4); the author's full C/Python
supplement is kept verbatim in `supplement/`.
