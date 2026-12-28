# REVIEW_TRIAGE — PaperBruenDrudge

All reviews are on one frozen revision at a time: the four families are dispatched together
with the same complete remit (prompt built by `reviews/reviews_build_prompt.py`; frozen
prompts `reviews/prompt_full_rN.txt`), and the reports are stored in `reviews/`. Model refs:
Astra = `gpt-6.3-astra` (effort high); Opus = `claude-opus-5-5` (effort low); Fable =
`claude-fable-5-2` (effort medium); Argon = `gemini-4-argon` (thinking 8192). No machine or
host names in prompts or reports.

| round | revision (PAPER.md sha256) | frozen / dispatch start (UTC) | report end times (UTC) | reports received |
|---|---|---|---|---|
| r1 | r1 `6cb4fde08507ac4b…` | 2026-12-28T03:28:05Z | Argon 03:28:47, Opus 03:31:20, Astra 03:31:50, Fable 03:36:21 | 4 of 4: Astra 40, Opus 16, Fable 18, Argon 5 = 79 findings |
| r2 | r2 `af1550dff9244c97…` | 2026-12-28T04:02:30Z | Argon 04:02:41, Astra 04:05:36, Opus 04:06:20, Fable 04:10:48 | 4 of 4: Astra 28, Opus 12, Fable 20, Argon 2 = 62 findings |
| r3 | r3 `ad7794e610d1230e…` | 2026-12-28T04:21:05Z | Argon 04:21:27, Astra 04:23:59, Opus 04:24:00, Fable 04:28:25 | 4 of 4: Astra 41, Opus 10, Fable 14, Argon 8 = 73 findings |
| r4 | r4 `b29b0573f085c8e2…` | 2026-12-28T04:39:05Z | Argon 04:39:36, Astra 04:42:23, Opus 04:42:56, Fable 04:46:55 | 4 of 4: Astra 41 (with 18 minor), Opus 11, Fable 15, Argon 8 = 75 findings |
| r5 | r5 `ff38dc36109b3f31…` | 2026-12-28T04:49:40Z | Argon 04:49:57, Opus 04:53:02, Astra 04:53:14, Fable 04:58:36 | 4 of 4: Astra 51, Opus 14, Fable 20, Argon 1 = 86 findings |
| r6 | r6 `401658d1d708f9…` | 2026-12-28T05:01:00Z | Argon 05:02:28, Astra 05:05:12, Opus 05:05:52, Fable 05:10:37 | 4 of 4: Astra 51, Opus 11, Fable 20, Argon 1 = 83 findings |
| r7 | r7 `6c67107194fbed08…` | 2026-12-28T05:16:05Z | Argon 05:16:50, Opus 05:18:54, Astra 05:20:16, Fable 05:24:57 | 4 of 4: Astra 53, Opus 12, Fable 20, Argon 1 = 86 findings |
| r8 | r8 `1ae2301b4d4fff68` | 2026-12-28T05:26:00Z | Argon 05:26:23, Opus 05:28:44, Astra 05:29:10, Fable 05:33:19 | 4 of 4: Astra 33 (12 minor), Opus 8, Fable 9, Argon 1 = 51 findings |
| r9 | r9 `e18669f63f01853f` | 2026-12-28T05:34:05Z | Argon 05:34:22, Opus 05:36:54, Astra 05:37:07, Fable 05:42:42 | 4 of 4: Astra 16 (12 minor), Opus 8, Fable 8, Argon 1 = 33 findings |
| r10 | r10 `e404ae6e6fd8284c` | 2026-12-28T21:13:22Z | Argon 21:14:07, Opus 21:14:33, Astra 21:17:17, Fable 21:20:58 | 4 of 4: Astra 58 (4 major), Opus 5, Fable 19, Argon 5 = 87 findings; verdicts Astra major revision, Opus/Fable/Argon minor revision (Lean core added in r10) |
| r11 | r11 `2af2c7fcc6158f80` | 2026-12-28T21:26:48Z | Argon 21:27:11, Opus 21:29:43, Astra 21:31:29, Fable 21:35:49 | 4 of 4: Astra 61, Opus 12, Fable 24, Argon 8 = 105 findings, all minor/informational |
| r12 | r12 `b1767cda2d77cb3f` (final) | (not re-reviewed: round-11 fixes, listed below) | — | final text |

## Round 1 — reports on r1 (all four families, concurrent)

Verdicts: Astra **major revision** (40 findings), Opus **minor revision** (16), Fable
**minor revision** (18), Argon **minor revision** (5). The mathematics was confirmed by all
four families after line-by-line checks (no error found in any numbered statement or proof);
the major points were defects of the verification record written for r1 (machine A still
pending, script and comparator not matching the record, the independent program's subfield
embedding valid only for prime q, the negative-control wording), the description of §7
against the shipped programs, and the attribution of Theorem 1.2 to [Bcoll].

### Astra (`gpt-6.3-astra`) — `reviews/REVIEW_ASTRA63_R1.md`

| finding | sev | issue | disposition (in r2) |
|---|---|---|---|
| F1 | info | definitions, (P1), (1), (2) checked | no change |
| F2 | minor | (P4) needs a coefficient field where $q$ is invertible | **applied**: "rational-valued function" |
| F3 | info | Lemma 3.1, Theorem 1.2 checked | no change |
| F4 | minor | Theorem 1.2 attribution overstates [Bcoll] for general H | **applied**: §1, §10 reworded; GATE concordance: C2 = `EXISTS-PARTIAL` |
| F5 | minor | torus of order (q+1)² unspecified | **applied**: $T_2=\{(b,c)\in L^*\times L^*: N(b)=N(c)\}/F^*$ defined |
| F6 | info | model, Lemmas 4.1–4.2 checked | no change |
| F7 | minor | "$q=2,4,16,256$" reads as exhaustive | **applied**: "the known cases are" |
| F8 | info | §4, Lemmas 4.1–4.2 checked | no change |
| F9 | minor | tangent conclusion only for P0; χ asymmetry; q+1 tangents exhaust | **applied**: symmetric sentence in Lemma 4.1, proof sentence, χ(t,s) convention |
| F10 | info | Lemmas 5.1–5.4 checked | no change |
| F11 | minor | uniqueness "by (b)"; sign relative to form | **applied**: Q zero set of c−c∘σ; sign relative to Φ_o |
| F12 | info | Lemma 6.1–6.3 checked | no change |
| F13 | minor | "4(q+1) classes are different" unjustified | **applied**: recovery of Q, ε and Sec/Ext from the class |
| F14 | minor | Remark 6.4 misses integrality / Theorem 1.2 | **applied**: remark reworded; O=∅ contradiction made direct (no Theorem 1.2) |
| F15 | minor | sign in Remark 8.1 not derived | **applied**: formula θ(⟨s⟩)=ε_o(−1)^{φ(s)+φ(s_o)}η(−a_o(s)); sum fixes constant |
| F16 | minor | rank mod primes vs Q; errata A′ pairing | **applied**: wording; errata §13 corrected to q+1−A′ |
| F17 | minor | Remark 8.4 counterexample incomplete | **applied**: n_R=(q+1)/2 sentence; [GMP18] distinctness cited |
| F18 | minor | Problems 8.2–8.3 need qualification | **applied**: "up to complementation", "the searches of §7 leave" |
| F19 | info | §7, pgm.py, census.py checked | no change |
| F20 | minor | how $q+2$ identifies the classes | **applied**: distributions + q+2 ties/2 classes + bd_check wording |
| F21 | minor | `parts.py` description (spread lines are `Y`) | **applied**: §7 bullet recast; errata §9 |
| F22 | minor | T patterns vs transversals | **applied**: $(q+1)^2$ and C0-translates noted |
| F23 | minor | overstated tests (`structure_check` (3), `bd_check` sample, `identities`) | **applied**: §7 reworded; statement sheet; errata §10–11 |
| F24 | minor | `yspan.py` character restrictions; floating rank; PASS omits rank | **applied**: restrictions stated; "numerically" |
| F25 | info | numerical census checked | no change |
| F26 | minor | group C sentence vs `full.log`; "no class at all"; complements | **applied**: §7 pointer to §9.2/errata; "no class with 0<x<q²+1"; "up to complementation" |
| F27 | major | `run_suite.sh` limits/commands do not match record | **applied**: script rewritten to the actual commands; limits documented (errata §6; REPRO §2) |
| F28 | major | `compare_logs.py` too weak; machine A missing | **applied**: strict comparator (missing files, whitelists, statuses); both reports ALL_STAGES_PASS |
| F29 | major | `indep_bd.py` subfield embedding valid only for k=1; q=9 | **applied**: program restricted to prime q (raises otherwise); q=9 note corrected |
| F30 | minor | LP failures treated as infeasible; no exact certificates | **applied**: status 2 = infeasible, else raise; caveat in §9.3/REPRO |
| F31 | major | control numbers wrong; droplast check incomplete | **applied**: positive base-line counts vs class sizes 65/403; k_0-max class, symmetry and difference checked; UNKNOWN 45 s stated |
| F32 | minor | evidence outside review material; `run_check.sh` exit status | **applied/noted**: archive in the deposit; errata §12 |
| F33 | info | numbered inventory checked | no change |
| F34 | minor | stale labels in `bd_check.py`; gate/README "§9" | **applied**: errata §11; gate concordance |
| F35 | minor | NUMBERS/sheets wording; placeholders | **applied**: records corrected; final-text reconciliation at the end of the rounds |
| F36 | minor | "what is new" sentence vs gate | **applied**: §1/§10 rewritten; LAYER15 corrected |
| F37 | minor | search log counts, seven queries, Zenodo scope | **applied**: SCOUT §0.2/0.5/0.6/0.9 and §10 corrected |
| F38 | minor | abstract "(§10)"; "Final version" / frozen token | **applied** (abstract); **declined**: the "Final version, date." line and the backticked pin are required by the house format checker (`check_paper_format.py`), as in the published series |
| F39 | minor | [Ro13] arXiv id; AI paragraph wording | **applied** (arXiv id removed); **declined** (AI paragraph must be the canonical verbatim text; scope sentence added as in previous papers) |
| F40 | info | limits checked | no change |

### Opus (`claude-opus-5-5`) — `reviews/REVIEW_OPUS55_R1.md`

| finding | sev | issue | disposition |
|---|---|---|---|
| F1 | minor | Theorem 1.2 attribution | **applied** (as Astra F4) |
| F2 | minor | Cauchy's theorem missing in Cor 1.3(b),(c) proof | **applied** |
| F3 | minor | Lemma 4.1: ⟨l⟩∈Q_d and q+1 tangents | **applied** |
| F4 | minor | Remark 6.4 accuracy | **applied** (as Astra F14) |
| F5 | minor | parts/relaxed selection vs paper | **applied** |
| F6 | minor | middle parameters: ρ=0 plain census, ρ=8 excl | **applied** |
| F7 | minor | yspan "every character" | **applied** |
| F8 | minor | machine A missing; stale LAYER14 fragment | **applied** |
| F9 | minor | q=8 x=25 limits; errata names a non-existent log | **applied**: errata §6 corrected; limits documented |
| F10 | minor | structure_check (3) claimed, not implemented | **applied**: statements corrected; errata §10 |
| F11 | minor | NUMBERS yspan "9 entries" | **applied** |
| F12 | minor | pin stale; version token | **part**: the final text is pinned separately (`records/frozen_revision_r6.txt`); "Final version" kept (house rule) |
| F13 | minor | abstract vs LAYER14 (§10) | **applied** |
| F14 | minor | acknowledgements Lean wording | **declined**: canonical verbatim paragraph required; scope sentences present |
| F15 | info | [Ro13] arXiv id | **applied** (removed) |
| F16 | info | SCOUT drafting artefact | **applied** |

### Fable (`claude-fable-5-2`) — `reviews/REVIEW_FABLE52_R1.md`

| finding | sev | issue | disposition |
|---|---|---|---|
| F1 | info | mathematics §§2–6, 8 checked | no change |
| F2 | minor | Cor 1.3(b) known cases | **applied** |
| F3 | minor | Remark 6.4 vs Lemma 5.4 proof | **applied** (direct contradiction) |
| F4 | major | parts.py T vs spread lines | **applied** |
| F5 | minor | §7 omissions: total-weight eq; identification; ties; numeric rank; single x for C | **applied** |
| F6 | info | numbers; pointer to the full.log gap | **applied** (pointer) |
| F7 | major | machine A not in record | **applied** |
| F8 | minor | run_suite mismatch; limits; errata names | **applied** |
| F9 | minor | droplast control | **applied** (as Astra F31) |
| F10 | minor | indep_bd only for prime q | **applied** |
| F11 | minor | placeholders; pin vs r1 | **applied** (records); final pin recorded at the end |
| F12 | minor | Theorem 1.2 attribution | **applied** |
| F13 | minor | what is new vs gate | **applied** |
| F14 | minor | search record details; gate timestamps; SCOUT residue | **applied**: §10 and SCOUT; GATE concordance timing paragraph |
| F15 | minor | Remark 8.1 wording; errata pairing | **applied** |
| F16 | minor | records / stale labels | **applied** |
| F17 | minor | presentation: §10 in abstract; version tokens; clashes; garbled §9.5; torus | **applied** (abstract, (P6) field size N, §9.5 rewritten, torus defined); "Final version" kept (house rule); other clashes left (manuscript notation) |
| F18 | info | limits; acknowledgement tension | **noted/declined**: the canonical AI paragraph is verbatim as the house checker requires; §9.1 states no independent human referee has read the paper |

### Argon (`gemini-4-argon`) — `reviews/REVIEW_FULL_R1_ARGON.md`

| finding | sev | issue | disposition |
|---|---|---|---|
| F1 | minor | abstract "(§10)" | **applied** |
| F2 | minor | (P4) application needs lines through 0 (sums of η∘a_o) | **applied**: all three kinds of lines checked in the proof of Theorem 1.4 |
| F3 | minor | multiplicities of the three roots in the Weil step | **applied** |
| F4 | minor | 4(q+1) classes distinct; uniqueness | **applied** (as Astra F13) |
| F5 | info | full.log gap already disclosed | no change |

### Record corrections made with r2 (not paper text)

- `REPRO.md`: both machines' comparison reports ALL_STAGES_PASS, timings for both, the
  re-run outcomes (including q=7 x=25 INFEASIBLE 2410 s), the exact `run_suite.sh` commands
  and limits actually used, the prime-q restriction of `indep_bd.py`, the LP caveat.
- `records/repro/compare_logs.py` stricter (missing files, statuses, whitelists);
  `records/repro/machine_a_compare.txt`, `machine_b_compare.txt`.
- `records/repro/negative-controls` (`negctl.py`, `negctl.log`) rewritten.
- `records/repro/run_suite.sh` rewritten to the actual commands.
- `SUPPLEMENT_ERRATA.md` items 6, 9–13 added/corrected.
- `GATE.md` concordance (timing; C2 `EXISTS-PARTIAL`; C17 wording).
- `SCOUT.md` counts/queries/Zenodo corrected.
- `NUMBERS.md`, `STATEMENT_SHEET.md`, `LAYER13_BLIND.md`, `LAYER14.md`, `LAYER15_CLAIMS.md`
  corrected as listed above.


## Round 2 — reports on r2 (all four families, concurrent)

Verdicts: Astra **major revision** (28 findings), Opus **minor revision** (12), Fable
**minor revision** (20), Argon **accept** (2). All four confirmed the proofs of §§3–6 line by
line. The round-1 additions to Remark 8.4 turned out to contain a wrong point count (the
points of Q\{R} lose the secant PR: n_P=(2q²+q−1)/2) and to be false at q=3 (there the
exchanged class is a complement), and the q=7, x=25 exclusion result was stated inconsistently
in §7, §9.2 and §11.

### Astra (`gpt-6.3-astra`) — `reviews/REVIEW_ASTRA63_R2.md`

| finding | sev | issue | disposition |
|---|---|---|---|
| 1 (F1) | major | Remark 8.4 count n_P | **applied**: n_P=(2q²+q−1)/2 on Q\{R} |
| 2 (F2) | major | Remark 8.4 false at q=3 | **applied**: q>3 restriction; q=3 exception noted; six value classes checked |
| 3,4,5,6,8 (F3–F6,F8) | info | §§2–6 checked | no change |
| 7 (F7) | minor | Theorem 1.4: form fixed before sign | **applied** |
| 9 (F9) | minor | Q recovered via Tan vs c−c∘σ | **applied**: Q zero set of c−c∘σ; σ exchanges T± |
| 10 (F10) | minor | Remark 6.4 FFT vs exact; duplicated sentence; o∈P0 | **applied**: exact recomputation (`yspan_exact_small.log`), sentence removed, o∈P0 assumption |
| 11 (F11) | minor | gate C18 "fail"; NUMBERS 183 vs 184 | **applied**: wording; 184 and 139 entries (323 q) recorded |
| 12 (F12) | info | §7 model checked | no change |
| 13 (F13) | minor | §7 formula / letter M | **applied**: formula with v=(q+1)(q²+1); Z/((q+1)(q²+1))Z |
| 14 (F14) | minor | identification by distributions overstated | **applied**: q+2 counting argument + bd_check; distributions no longer claimed as identification |
| 15 (F15) | info | partial systems checked; errata §9 wording | **applied** (errata wording: weaker system, stronger conclusion) |
| 16 (F16) | minor | structure_check iterations q(q²+q); identities random | **applied** (§7 and NUMBERS reworded) |
| 17 (F17) | minor | yspan domains; m undefined; rank flag | **applied** (ψ_m defined; domains stated; flag note) |
| 18 (F18) | minor | middle-parameter statements inconsistent | **applied** (§7, §9.2, §11, Problem 8.2 consistent) |
| 19 (F19) | minor | excluded-only subgroup mislabelled; the two q=7 solutions | **applied** (PG(3,8); distributions) |
| 20 (F20) | major | comparator whitelists too wide; machine flag; statuses | **applied**: comparator rewritten keyed by q, machine A/B flag, checksum/tab/spanning/status checks; reports ALL_STAGES_PASS |
| 21 (F21) | minor | pgm.solve statuses; run_check exit / token check | **applied/noted**: errata §14, §17 (shipped code kept verbatim) |
| 22 (F22) | minor | both-machine scope; errata limits sentence | **applied** (§9.2 qualifier; errata §6; REPRO) |
| 23 (F23) | info | indep_bd checked; q=5 log supplied | **applied** (log added to the prompt records) |
| 24 (F24) | minor | records: LAYER14 rows 17, 25; NUMBERS (P5)/(6.2) | **applied** |
| 25 (F25) | minor | Theorem 1.2 heading / contribution list | **applied** (heading; §10 list; C6 in list) |
| 26 (F26) | minor | "quoted from [BD99]" too strong; Remark 8.4 attribution | **applied** (§9.1 distinguishes; Remark 8.4 now proven directly) |
| 27 (F27) | minor | front matter "Final version"; AI paragraph | **part**: "Final version" line and pin required by the house format checker — kept; AI paragraph canonical verbatim — kept |
| 28 (F28) | info | no substantive issue; Weil-library remark | **applied** (parenthetical on Weil's bound in the library removed) |

### Opus (`claude-opus-5-5`) — `reviews/REVIEW_OPUS55_R2.md`

| finding | sev | issue | disposition |
|---|---|---|---|
| F1 | minor | Remark 8.4 count | **applied** |
| F2 | major | q=7 x=25 inconsistency; "settles" | **applied**: uncertified CP-SAT INFEASIBLE for ρ=5, complementation, §7/§9.2/§11 consistent |
| F3 | minor | Theorem 1.2 header, "not new", C consequence | **applied** |
| F4 | minor | Cauchy | **applied** |
| F5 | minor | duplicated sentence in Remark 8.1 | **applied** |
| F6 | minor | AI paragraph / README | **part**: canonical paragraph kept (house rule); errata §16 records the README status |
| F7 | minor | notation ε/ν/M/κ₀/a | **applied**: ε→ω, ν→λ in (P5), M→v; κ₀ and a_d left (local; no clash of scope) |
| F8 | info | residues of the middle-parameter runs | **applied** |
| F9 | info | abstract qualifier | **applied** |
| F10 | minor | records LAYER14 row 17; LAYER15 row 1 | **applied** |
| F11 | info | version tokens | **declined**: required by the house format checker (`check_paper_format.py`), as in the published series |
| F12 | info | check_class docstring | **applied**: errata §15 |

### Fable (`claude-fable-5-2`) — `reviews/REVIEW_FABLE52_R2.md`

| finding | sev | issue | disposition |
|---|---|---|---|
| F1 | major | Remark 8.4 count | **applied** |
| F2 | minor | q=7 x=25 consistency | **applied** |
| F3 | minor | droplast control scope | **part**: wording corrected (feasible point; solver UNKNOWN 45 s); the solver was not run to completion |
| F4 | minor | LAYER14 rows 17, 22, change list | **applied** (rows updated; change list extended below) |
| F5 | minor | reconciliation placeholders; pin vs r1 | **applied**: final-text reconciliation sections written at the final revision; final pin recorded |
| F6 | minor | LAYER15 rows 1, 15 | **applied** |
| F7 | minor | comparator overstatement | **applied** (as Astra 20) |
| F8 | minor | Remark 8.1 duplicate / dangling phrase; statement sheet | **applied** |
| F9 | minor | Theorem 1.2 header; C2 in SCOUT; C6 in §10 | **applied** |
| F10 | minor | (P3) one-line proof | **applied** |
| F11 | minor | proof omissions (Lemma 4.1 rays/elliptic; Cauchy; Lemma 6.3; Theorem 1.1 distinctness; a,a′ before defined) | **applied** |
| F12 | minor | notation | **part** (as Opus F7; Q field size in (P6) fixed) |
| F13 | minor | identity tests sampling | **applied** |
| F14 | minor | STATEMENT_SHEET | **applied** |
| F15 | info | group C | noted |
| F16 | info | acknowledgements vs README | **applied**: errata §16 |
| F17 | info | GATE timing / frozen sheet row C17 | **applied**: concordance timing paragraph |
| F18 | info | NUMBERS garbled entries | **applied** |
| F19 | info | abstract / §7 qualifier | **applied** |
| F20 | info | Problem 8.2 wording | **applied** |

### Argon (`gemini-4-argon`) — `reviews/REVIEW_FULL_R2_ARGON.md`

| finding | sev | issue | disposition |
|---|---|---|---|
| F1 | minor | duplicated sentence in Remark 8.1 | **applied** |
| F2 | info | root multiplicities in Lemma 6.2 | noted |


## Round 3 — reports on r3 (all four families, concurrent)

Verdicts: Astra **minor revision** (41 findings), Opus **minor revision** (10), Fable
**minor revision** (14), Argon **accept** (8, all informational except one minor record
note). All four found no error in any numbered statement or proof; the remaining points
were the pin/reconciliation records (still pointing to r1 at r3), the q=3 sentence of
Remark 8.4 that was not supported by its one-value coincidence, the ellipticity forward
reference in Lemma 4.1, the family count in §7, the controls and the comparator wording.

### Transcriptions of the dispositions

- **Astra R3.** F1,F2,F4,F6–F12,F14,F17,F19,F22,F23,F31,F33,F34,F41 info (checked, no
  change). F3 applied (for odd q / even q split of the C consequence). F5 applied (direct
  nondegeneracy and q²+1 count; type list; forward reference removed). F13 applied (Remark
  6.4 wording; `yspan_exact_small.py` named and deposited). F15 applied (q=3 exception
  removed; odd q>3 only). F16/F3 (Opus) applied (2(q+1) per family, one orbit of S/C0
  each). F18 applied (comparator forbids unexpected status tokens; every reproduced line
  equals the shipped one). F20 applied (T-pattern identification from Lemma 4.1). F21
  applied (NUMBERS wording, T4 120/120, structure_check loop). F24 applied (residues
  {4,5} at x=25; wording on the q=7 case). F25 applied (0<x<q²+1 in Problem 8.2). F26
  applied (prebuild list includes q=8; REPRO lists the xonly commands). F27 applied
  (errata §6 corrected). F28 applied/documented (full.log extra lines in shipped blocks
  now rejected; heavy statuses exact; allow_other_q documented as the concatenated-file
  convention). F29 applied (witness = normalised known class; exact model check; the
  shipped droplast drops a non-normalised vector — errata §18). F30 applied (same solution
  counts asserted equal). F32 noted (the archive and full logs are in the deposit).
  F35 applied (pin r4, reconciliations written, notation ω). F36 applied (NUMBERS pairs;
  errata §7 corrected; heading narrowed). F37 applied (LAYER15 reconciled). F38 applied
  (abstract wording "records inspected"; concordance timing kept). F39 applied (abstract
  phrasing "by counting normalised invariant solutions and comparing their point-count
  distributions with the known examples"). F40 **declined** (house checker requires the
  "Final version" line, the pin and the canonical AI paragraph in order; the conflict is
  recorded here as the resolution).
- **Opus R3.** F1 applied (direct q²+1 count and quadric type list). F2 applied (Lemma 5.2
  strengthened: every line not through 0 has both values). F3 applied (family count).
  F4 applied (loop wording; NUMBERS). F5 applied (Problem 8.2: uncertified CP-SAT, [B25]
  preprint). F6 applied (pin r4, reconciliations). F7 applied (§9.1 [LN] wording). F8
  applied/documented. F9, F10 **declined** (house-format constraints; scope sentences
  present).
- **Fable R3.** F1 applied; F2 applied (q=3 assertion removed); F3 applied (uncertified
  phrasing; witness control; droplast note); F4 applied (family count); F5 applied
  (structure_check wording; NUMBERS; sheet); F6 applied (errata §6; REPRO commands);
  F7 applied (same counts); F8 applied (script named); F9 applied (ellipticity moved to
  §4; distinctness sentence reworded without forward use of L, Q, ε); F10 applied
  (semisimple step); F11 part (ϑ, B renamed; other clashes local and declined);
  F12 applied (NUMBERS); F13 applied ("not carried out here" added); F14 applied (Argon
  note in §9.1; SCOUT wording; Zenodo record id 25580394 / DOI …25580393).
- **Argon R3.** F1–F3, F5–F8 info no change. F4 applied (pin r4; reconciliations; ω).

### Note on the round-4 text

After round 3 the text was frozen as r4 (`records/frozen_revision_r4.txt`), after round 4 as r5 (`records/frozen_revision_r5.txt`) and after round 5 as r6 (`records/frozen_revision_r6.txt`) with the
final-text reconciliation sections of `LAYER13_BLIND.md`, `LAYER14.md` and
`LAYER15_CLAIMS.md` written and the title block pinning r4.


## Round 4 — reports on r4 (all four families, concurrent)

Verdicts: Astra **minor revision** (41 items, 18 of them minor), Opus **minor revision**
(11), Fable **minor revision** (15), Argon **accept** (8 informational). No error in any
numbered statement or proof was found; the remaining points were one false sentence in the
proof of Lemma 5.2 (sum of ±1 values), the q=13 residues of Problem 8.2, the exclusion
control wording, several record inconsistencies (STATEMENT_SHEET, errata §3/§7, REPRO's
both-machine sentence, the r4 pin), the description of parts.py/relaxed.py and of the
comparator, and the Remark 8.1 sign derivation. Dispositions (applied unless marked):

- **Astra R4.** F5 (w=vξ), F8 (constant-value argument), F9 (completing-the-square identity
  for the norm sum), F11 (t∉Fs), F15 (Ext(Q′)∪T^ε(Q′) wording), F17 (intermediate identity
  for ϑ added; “not carried out here” removed), F22 (parts.py defaults; relaxed.py bounds),
  F24 (“selected identities and instances”), F26 (g generator, primitive ζ), F28
  (“subject to the uncertified solver result”), F31–F32 (comparator semantics stated; added
  group-C blocks must carry an INFEASIBLE x-line; status strings and prebuild content
  checked), F33 (driver error-token check before SUITE_DONE; individual exit statuses not
  recorded, stated), F35 (control wording: witness algebraic, CP-SAT 30 s UNKNOWN; droplast
  cannot free a known class, UNKNOWN 45 s; infeasibility rests on the 2410 s run), F36
  (REPRO scope sentence qualified), F39 (STATEMENT_SHEET reconciled, final reconciliation;
  errata §7 corrected), F40 (§1 attribution neutral: “Part (a) is an application of …”).
  F29 (solver-status wrapper): **part** — the comparator rejects unexpected status tokens
  and every reproduced line equals the shipped one; the shipped code is kept verbatim and
  the limitation is recorded. F1–F4,F6,F7,F10,F12–F14,F16,F18–F21,F23,F25,F27,F30,F34,F37,
  F38,F41 info no change. F12 (yspan_exact_small.py supplied) — the script is in the deposit
  and was added to the prompt record list.
- **Opus R4.** F1 (Problem 8.2 residues moved/expanded: q=13 allowed 0,1,7,8, complement
  leaves 0 and 8, C0-invariant classes 7,8), F2 (control wording), F3 (“looping over every
  point e≠⟨1⟩, taken as the second point …”), F4 (w=vξ; type list dropped), F5 (ϑ formula
  now derived), F6 (torus proof note added), F7 (“minimum over admissible ψ of its left
  side”), F8 (records reconciled). F9 (house-format conflict) **noted/declined** as before;
  F10 (identification caveat added to §9.3); F11 info.
- **Fable R4.** F1 (Lemma 5.2 proof sentence), F2 (Problem 8.2), F3 (“subject to the
  uncertified solver result”; “[B25] is a separate classification statement”), F4 (control
  wording; comparator heavy-status note), F5 (STATEMENT_SHEET reconciled), F6 (LAYER13
  reconciliation extended; duplicate LAYER14 heading removed; change list extended), F7
  (NUMBERS, errata §3/§6/§7, REPRO, triage r1 pin fixed), F8 (REPRO table distinguishes
  deposited xonly commands from the loop used on the machines), F9 (parts.py defaults,
  relaxed.py), F10 (quad range q=3,5,7), F11 **part** (remaining local notation clashes
  declined), F12 (script supplied), F13 (“two further machines”), F14 (GATE timing header
  sentence aligned with the concordance), F15 noted.
- **Argon R4.** All informational; no change.

### Note on the round-5 text

After round 4 the text was frozen as r5 (`records/frozen_revision_r5.txt`); the
reconciliations in LAYER13/14/15 and STATEMENT_SHEET were updated for r5.


## Round 5 — reports on r5 (all four families, concurrent)

Verdicts: Astra **minor revision** (51 items, with the remaining minors on records and the
driver/comparator), Opus **minor revision** (14), Fable **minor revision** (20), Argon
**accept** (1 informational). No error in any numbered statement or proof was found. The
round-5 fixes (r6) were: (P3) equal-split justification; the direct c−c∘σ computation in
the distinctness sentence; the Lemma 5.2 proof variable renamed (u); the Remark 8.1
"first version" sentence; Problem 8.2 residue wording; the §7 identity/character-check
wording; the §9.1 review and blind-restatement wording (model name removed); the §9.2
comparator/driver/duplicates wording; the §9.3 identification caveat; the §9.4 control
numbers/bounds/typos; the §10 gate paragraph (signed rows then concordance); §11 wording on
(P3); the abstract "(uncertified CP-SAT)"; and the record reconciliations (STATEMENT_SHEET
rows, LAYER13 sentence, LAYER14 row 7 and r5–r6 reconciliation, LAYER15 quote, SCOUT §5 and
[BP08], SUPPLEMENT_ERRATA items 7/13/14/19/20, REPRO software versions and wording, GATE
amendment note, comparator prebuild/dead code, negctl docstring/bounds). Declined as before:
removing the house-mandated "Final version" line/pin and reordering the canonical AI
paragraph (the format checker compares the canonical sentences in order).


## Round 6 — reports on r6 (all four families, concurrent)

Verdicts: Astra **minor revision** (51 items), Opus **minor revision** (11), Fable
**minor revision** (20), Argon **accept** (1). No error in any numbered statement or proof.
Fixes in r7: (P3) double count with the q+1 tangents through an off-Q point; Lemma 4.1
independence sentence; Lemma 3.2 product-of-factors clause; the [E] indicator convention
moved to §2; the Lemma 5.2 proof variable renamed y; Remark 8.1 "according to the logs of
superseded/"; §9.1 review timeline ("11 s to about 10 minutes") and the non-independence /
limited-depth sentence, the proof-vs-identity-checks sentence, the house-format note;
§9.2 order-17 xonly commands additionally run on machine A (log in
records/repro/machine_a/11_sub17_q13_xonly.log), locations of yspan_exact_small.py and
negctl.py stated; GATE prior_art_finished_at 03:10Z; records: LAYER14/15 quotes, STATEMENT
SHEET Lemma 5.1 row, SCOUT §2 quote, errata §20 pointer, run_suite.sh token list, triage
revision references.


## Round 7 — reports on r7 (all four families, concurrent)

Verdicts: Astra **minor revision** (53 items), Opus **minor revision** (12), Fable
**minor revision** (20), Argon **accept** (1). No error in any numbered statement or proof.
Fixes in r8: (P3) tangent-split sentence made accurate with the coordinate picture and the
double count N_+=N_-=q(q^2+1)/2; the §1 torus sentence deleted; Lemma 5.2 proof variable
renamed z; Lemma 4.1 independence reason added; §9.1 review-family wording (three vendor
families, one with two models); the title block pins supplement and text in the r7 record
(supplement sha 877c25d1); §9.5 solver-status limitation sentence; record alignments
(STATEMENT_SHEET eq. (4) cites (M) and (T2); LAYER14 row 4; errata §14 wording; REPRO
excluded-only/prebuild wording; indep_bd.py docstring). Declined again: removing the
house-mandated "Final version" line and canonical AI paragraph (format checker).


## Round 8 — reports on r8 (all four families, concurrent)

Verdicts: Astra **minor revision** (33 items), Opus **minor revision** (8), Fable
**minor revision** (9), Argon **accept** (1). The r7 parenthetical in (P3) was wrong as
written (elliptic-quadric coordinates); r9 replaces it by the count via [Ih24, §5.1.1]
(|T±| = (q²+1)(q+1)/2, transitivity of O⁻(4,q) on Q) and the double count; also fixed:
the Lemma 5.2 dummy variable (λ), the Remark 8.4 opening, the o∈P1 symmetry sentence in
Theorem 1.4, pairwise-distinct rotations in §7, the solver-status description in §9.5,
the comparator whitelist sentence in §9.2, STATEMENT_SHEET row (3), and the
"leaves only the C0-invariant classes" phrasing in the records.


## Round 9 — reports on r9 (final text; all four families, concurrent)

Verdicts: Astra **minor revision** (16 items), Opus **minor revision** (8), Fable **minor
revision** (8), Argon **accept** (1). All four confirmed no error in any numbered statement
or proof and that the mathematics is sound; the r9 (P3) count via [Ih24, §5.1.1] was
accepted by Opus, Fable and Argon. The remaining findings were wording and record-level
points; the final text stays at r9 (frozen), and the record-only items were applied:

- Record-only fixes applied after round 9: `SUPPLEMENT_ERRATA.md` §16 ("four automated model
  reviews"); `LAYER14.md` row 2 (bd_check (d) sampled transversals); `STATEMENT_SHEET.md`
  Lemma 3.1 (g stabilises L); `GATE.md` dependency columns C1 (adds C6), C4 (adds C2, C22)
  and the concordance timing paragraph (claim sheet 02:50Z, reproduction 02:56Z); the
  small.log comparator requires the x=25 lines (see `compare_logs.py`); the
  "leaves only the C0-invariant classes" phrasing in the records (already replaced).
- Text-level minor suggestions not applied to the frozen r9 text (recorded for a future
  revision; none affects a statement, proof or number): condensing the (P3) sentence
  (Astra F2), the Remark 8.4 opening "The group is needed in the last step" (Astra F15),
  the §7 rotation-distinctness sentence (Astra F18), the "sums of (P5)" wording (Astra
  F21), the Corollary 1.3(c) Cauchy sentence (Opus), the Remark 6.4 wording (Opus), the
  acknowledgement paragraph and front-matter version-token conflict (all rounds; retained
  because the house format checker requires the "Final version" line, the pin and the
  canonical AI paragraph).
- The hand-back records the final text as r9; the remaining minor suggestions are listed
  here and in the hand-back for the author's decision.


## Round 10 — reports on r10 (first text with the Lean core; all four families, concurrent)

Dispatched 2026-12-28T21:13:22Z on r10 (`PAPER.md` sha `e404ae6e…`), the text that added §9.6, the title "with a Lean 4 core", the abstract sentence, the §11 limits and the records of the Lean layer. Reports: Argon 21:14:07Z (5 findings), Opus 21:14:33Z (5), Astra 21:17:17Z (58: 4 major), Fable 21:20:58Z (19). All four confirmed no error in any numbered statement or proof; all findings concern the Lean record, the front matter and the verification record.

Disposition (all applied in r11 unless marked):

- **Placeholder pin (all four).** The title block read "pinned at commit `PINSHA`" — an unfilled placeholder. Fixed: the commit `bf56c8ac…` is in the title block.
- **Stale pre-Lean records (all four).** `STATEMENT_SHEET.md`, `LAYER13_BLIND.md`, `LAYER14.md`, `LAYER15_CLAIMS.md`, `GATE.md`, `SCOUT.md` named r9 as final or said "no Lean core"; fixed: all point to `records/frozen_revision_r11.txt`, the gate addendum and Stage 6 supersede the no-Lean sentences, and the r10 round is recorded in this file.
- **§9.5 opening sentence (Argon F2, Astra F45).** "The proofs are prose; no machine checks them" contradicted §9.6; rewritten to say the printed prose is not machine-checked, the Lean core covers only §9.6, and lists what rests on the printed proof.
- **Abstract scope (Opus F2, Fable F5, Astra F38).** Reworded: "the classification part of Theorem 1.1 for $C_0$", "the $C_0$ consequence of Theorem 1.2", no section reference in the abstract (Fable F6).
- **Weil hypothesis (Opus F3, Fable F3, Astra F36).** The definitions `WeilBoundSplit`, `Weil3`, `Theorem11C0` are now restated in §9.6 alongside (P6); a sentence says the consistency of `WeilBoundSplit` is not established in Lean and rests on that reading; `records/lean_statements_full.txt` (the `#check @` output with all binders) was added; `NonVacuity.bd_PG33` mentioned. A kernel-checked instance of `WeilBoundSplit` was not added (declined for scope; recorded as a limit).
- **Bridge module and linters (Fable F4, Astra F42).** §9.6 now says the 49 bridge declarations are 36 aliases and 13 definitional unfoldings, no bridge to a Mathlib structure, and that the library files switch off `linter.unusedSectionVars` / `linter.unusedSimpArgs`.
- **Mutation survivors wording (Fable F12), addendum module count (Fable F11), "(PAPER names in brackets)" (Fable F11), §9.6 scope wording of `bd_satisfies_theorem11` (Astra F37), lemma 6.3 `F^*`-invariance (Astra F40), LAYER14 (P3)/(P5)/(5) rows (Astra F41), LAYER14 old rows (Fable F15)**: all fixed in the text/records.
- **§9.2 prebuild count (Astra F27 major, Fable F8).** §9.2 now says the machine logs print `tables 56`, the deposited `run_suite.sh` prebuild list has 58 pairs (the pair $(2,3)$ additional), the comparator accepts either, and the machine runs used the earlier list.
- **Aggregate solver status (Astra F28 major).** The defect of the shipped `pgm.solve` (an unrecognised status leaves the previous status) is a property of the author's code, disclosed in §9.5; it is not changed (the author's supplement is kept verbatim), and §9.5 keeps saying that the printed aggregate statuses cannot exclude a hidden non-standard status.
- **§9.1 review coverage (Fable F2, Opus F1).** §9.1 now states that the r10 text adding §9.6 was reviewed in round 10.
- **Battery numbers qualifier (Fable F16).** §9.1 quotes layer 8 as certifying 48 of 293 (the rest unresolved or invalid, not success).
- **Host names (Fable F13).** The copies of the battery report and gate log in `records/lean_battery/` and `records/lean_gate/` have the account/home path scrubbed.
- **Smaller items applied**: (P3) sentence rewritten with the similarity argument (Astra F2, F10); §7 normalisation parenthesis (Astra F20); §7 (P5) instances wording (Astra F23); "nontrivial candidate" for $C$ (Astra F26); Remark 8.4 opening (Astra F18); `negctl.py` docstring "solution counts" (Astra F35); `indep_bd.py` "LP" (Fable F15); SUPPLEMENT_ERRATA §3 duplicate clause; SCOUT §5 wording; STATEMENT_SHEET rows (1)–(5) closing cells; frozen-revision labels.
- **Declined / noted (no text change)**: notation $(a_0$ vs $a_o$, $c_3$; Fable F14) — the notation is the author's and consistent; Lemma 3.2 Zsigmondy citation (Astra F5); Remark 8.1 last implication wording (Astra F15); independent identification wording (Astra F33); §9.3 statement "external identification" (Astra F33) — the caveat is already in §9.3 and §11; q=7 INFEASIBLE replication (Fable F9) — remains a stated limit (§9.2, §9.5); Lenstra/large restructure suggestion (Astra F56) — the house format places the full verification record in the paper; the $a_0$/$a_o$ and $c_3$ renames.


## Round 11 — reports on r11 (all four families, concurrent; all minor revision)

Dispatched 2026-12-28T21:26:48Z on r11 (`PAPER.md` sha `2af2c7fcc6158f80`, the text with all round-10 fixes). Reports: Argon 21:27:11Z (8 findings), Opus 21:29:43Z (12), Astra 21:31:29Z (61), Fable 21:35:49Z (24). All four confirmed no error in any numbered statement or proof; all findings are record/wording.

Applied in **r12 (final)**:

- `records/lean_battery/summary.md` heading scrubbed ("(jack)" → "(machine A)"); `LAYER13_BLIND.md` final-text reference set to `records/frozen_revision_r12.txt`.
- §7: the "used only after Theorem 1.4" sentence corrected (lines tangent to no quadric after Theorem 1.4; the spread lines earlier through $x=(q^2+1)/2$, Theorem 1.2(b)); the "nontrivial candidate" sentence now cites `census.py`'s orbit count instead of Theorem 1.2(b); the distinctness parenthetical reworded ($c-c\circ\sigma$ determines $Q$ up to the sign of $\varepsilon$ and $T^\varepsilon(Q)$ the sign).
- §9.2: the "every shipped line" sentence with the two skipped blocks of `enum_all_first_run.log`; the prebuild pairs written $(p,n)$.
- §9.6: "verbatim" replaced by "restated from the Lean source" with the file names; `NonVacuity.bd_PG33` described as it is; the mutation layer disclosure (33 declarations with no mutant generated, definitions not mutated, `weil_drops_hyp` rejected through the dropped binder).
- §9.1: the blind restatement sentence now says two families (prose blind restatement; Lean stage 6, not type-checked, compared by inspection).
- `REPRO.md` §5 qualified (heavy runs on machine A only; the $q=7$, $x=25$, $\rho=5$ exclusion is a single uncertified run).
- Records to r12.

Declined / noted (no text change): Bridge.lean docstring (author's file kept verbatim; the contradiction with §9.6 is recorded here), `bridge_line_iff` tautology (kept as a name anchor), the $q=7$ INFEASIBLE replication, the GATE "pre-formalisation" label (the gate was signed before the library was supplied; the addendum says so), "independent" re-implementation naming (§9.3 and §11 say it was written by the same assistant from the definitions without the shipped programs), the §9.2/REPRO comparator details already recorded in REPRO/§9.2.

r12 is the final text: the round-11 changes are editorial, are listed above, and were not sent to a further review round.
