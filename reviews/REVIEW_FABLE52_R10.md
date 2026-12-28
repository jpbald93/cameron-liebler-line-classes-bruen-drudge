**Verdict: minor revision** — I found no error in any numbered statement or proof after a line-by-line check, but the front matter, the Lean record and several verification records contain unresolved or stale items that must be fixed before the verification claims can be taken at face value.

**F1 (major) — title block.** "The Lean core is pinned at commit `PINSHA`" is an unfilled placeholder; §9.6 gives `bf56c8ac…`. The title block pins the text in `records/frozen_revision_r10.txt`, while `STATEMENT_SHEET.md`, `LAYER14.md`, `LAYER15_CLAIMS.md` and `LAYER13_BLIND.md` all name `frozen_revision_r9.txt` as the final text, and `REVIEW_TRIAGE.md` ends with "the final text stays at r9 (frozen)". Fix: insert the commit hash and make every record name the same final revision.

**F2 (major) — §9.1 versus `REVIEW_TRIAGE.md`.** The triage records nine rounds on r1–r9 and none on r10. The r10 text is the one that adds the Lean claims in the abstract, the title, §9.6 and §11. So "The text was reviewed by four automated reviews … on frozen revisions" does not cover the Lean-related statements. Fix: state in §9.1 that the Lean additions were not covered by rounds 1–9, or record the r10 round.

**F3 (major) — §9.6, Lean statements cannot be audited from the record.** Three gaps:
- The headline declaration is `theorem11C0_of_weil … : Theorem11C0 F L`. The definitions of `Theorem11C0`, `WeilBoundSplit` and `Weil3` are printed nowhere in the records; only a prose paraphrase appears in `LAYER14.md`. A reader cannot check that `WeilBoundSplit` faithfully states [LN, Theorem 5.41], nor whether `Theorem11C0` is one direction or both.
- `records/lean_statements.txt` omits `variable` binders. Examples: `etaSum_zero_of_tau : etaSum (phiA e a) W = 0`, `x_int`, `kdiff`, `four_lines`, `theorem11_only_if` appear without `hc`, `hinv`, `hF`, `hL`. The listed statements are therefore not the full statements.
- The battery lists `theorem11C0_of_weil` and `weil3_of_weilBoundSplit` under "no mutants generated", and layer 8 leaves both "unresolved". The only non-vacuity witness is `bd_PG33` (existence of a class at q=3).

Why it matters: a mis-stated Weil hypothesis would make the formal Theorem 1.1 vacuous, and nothing in the record excludes that. Fix: print the three definitions in §9.6; replace the statement list by `#check @…` output with all binders; add an instance check of `WeilBoundSplit` on a small field, or say plainly that its consistency rests on reading the definition.

**F4 (minor) — §9.6, "Mathlib bridges".** "`lean/BD/Bridge.lean` contains the definitional restatements, the aliases and the Mathlib bridges." Of the 49 bridge declarations, 36 are `alias` lines and 13 are `Iff.rfl`/`rfl` unfoldings. None links to a Mathlib structure: `IsIsometry` is not related to `QuadraticMap.Isometry`, contrary to the module docstring. `bridge_line_iff` is `X ↔ X` and has no content. `Bridge.lean` also switches off `linter.unusedSectionVars` and `linter.unusedSimpArgs`, so "linter 0 warnings in 28 files" is partly by suppression. Fix: say "definitional unfoldings and aliases; no bridge to Mathlib structures", and note the suppressed linters.

**F5 (minor) — abstract and §9.6, scope of the Lean claims.** "Theorem 1.2 for $C_0$": `theorem12_C0` proves only that x ∈ {0,(q²+1)/2,q²+1} for $C_0$-invariant classes, not parts (a) or (b). "Theorem 1.1 for $C_0$" lacks the count and distinctness of the 4(q+1) classes. "A Lean 4 formalisation of §§4–6" omits the tangent identification of Lemma 4.1, Lemma 4.2(iii), and the bound of Lemma 6.2. All of this is disclosed in §9.6, but the abstract and title block state it without qualification. Fix: the abstract should say "the $C_0$ consequence of Theorem 1.2" and "the classification part of Theorem 1.1 for $C_0$".

**F6 (minor) — abstract.** "A Lean 4 formalisation of §§4–6" is a section reference in the abstract. `LAYER14.md` (change 1) asserts "the abstract has no citation and no section reference". Fix one or the other.

**F7 (minor) — `GATE.md`, `SCOUT.md`, `LAYER13_BLIND.md`: stale "no Lean core".** Statements now contradicted by §9.6:
- Gate framing decision 7: "No Lean core (see PAPER §9.6)".
- Gate header: "no `.lean` file exists and none is planned".
- `SCOUT.md`: "No `.lean` file exists and none is planned".
- `LAYER13_BLIND.md`, header and Limits: "no Lean object exists for this paper", in the same file as Stage 6.

The gate also records `formalization_started_at: null`, yet a library labelled "v5" of about 7,700 lines was supplied at 18:46Z the same day. The gate's "pre-formalisation" timing is therefore unverifiable for the author's own Lean work. Fix: mark these sentences as superseded by the addendum and state when the Lean development began.

**F8 (minor) — §9.2 and `REPRO.md` §2, driver versus outputs.** The deposited `run_suite.sh` prebuild list has 31 (p,k) entries including (2,3), which gives 58 distinct tables. Both `machine_a_compare.txt` and `machine_b_compare.txt` report "field tables: tables 56", and the comparator accepts 56 or 58. So the machine runs were produced by an earlier driver than the one deposited, not only at the order-17 stage that §9.2 discloses. "The commands and limits below are those actually run" is therefore not exact. Fix: disclose that the prebuild step differed, or re-run with the deposited driver.

**F9 (minor) — §7, §8.2, §9.2, §11: the q=7, x=25, ρ=5 result.** The uncertified INFEASIBLE (2410 s, machine A only) contradicts in outcome the shipped run of the same command (UNKNOWN, 3000 s). The only solver-level positive control of the exclusion encoding returned UNKNOWN in 30 s; the witness is verified algebraically only. The text is honest about this, but "the completed search reports no further classes" still rests on one unreplicated run with the same OR-tools version. Fix: replicate on machine B or obtain a proof log. Alternatively derive the statement from [B25, Theorem 1.1] with Corollary 1.3(a): 5 is a primitive prime divisor of 7⁴−1, so it suffices to list which of the six classes have stabiliser order divisible by 5.

**F10 (minor) — (P3).** The sentence proving Σ_P η(Φ(P))=0 takes |T⁺|=|T⁻| from [Ih24, §5.1.1], a fact essentially equivalent to the parameter being (q²+1)/2. The detour through "(q+1)/2 tangents of each sign" at points of Q is unused in the double count. §11's "(P3) proves the class property … in one line" is true only for the row-space property, not the parameter. Fix: a self-contained argument is available: a similarity with non-square multiplier (e.g. σ in the model, where Φ(σP)=η₀Φ(P)) exchanges the two sign classes, so N₊=N₋. Or cite the formal `sum_eta_phiA`.

**F11 (minor) — §9.6 versus the gate addendum.** §9.6 says "library `BD`: 27 files … and the bridge module", and `Bridge.lean` imports 27 modules, consistent with "28 files" in the battery. The addendum says the author's zip has "26 modules `BD/*.lean`". Reconcile. Also "(`PAPER` names in brackets)" is unclear: the names are in backticks, not brackets.

**F12 (minor) — §9.6, description of mutation survivors.** "two are the parser's `False`→`True` artefact on a `¬`-conclusion": `O_P0_le_one` and `O_P1_le_one` conclude `False`, not a negation. The mutant is simply the trivial statement. Reword.

**F13 (minor) — records, host and user names.** `bruen_lean_report.md` contains "path: /home/jackagent/bruen_lean" and "Lean statement audit (jack)". The triage states no machine or host names appear. Remove them.

**F14 (minor) — notation.** The following are near-indistinguishable or overloaded:
- $a_0$ (element with $a_0^2=\eta_0$) versus $a_o$ (linear form of the direction $o$) versus $a$ (spread line) versus $a_d$.
- $\eta$ (character) versus $\eta_0$ (field element).
- $S$ (Singer cycle), $S_0,S_1$ (ray sets), $\mathcal S(z)$.
- $T^\pm$ (tangent sets) versus $T$ (sum in Lemma 6.2).
- $d$ (direction) versus $d$ (number of roots in (P6)).
- $c_0$, $c_3$ with no $c_1$, $c_2$ (stale numbering).

Fix at least $a_0$/$a_o$ and $c_3$.

**F15 (minor) — record staleness.** All of these are audit-trail defects, not mathematical ones:
- `LAYER14.md` rows 3 and 12 still write ε for ω; row 22 says "four A" where the paper says B.
- `GATE.md` C7 and C8 use ε for both the element of K and the sign.
- `STATEMENT_SHEET.md` rows (1)–(5) lack closing cells.
- `SUPPLEMENT_ERRATA.md` §3 has a duplicated clause ("subject to the uncertified solver result) subject to that solver result").
- `SCOUT.md` §5 "proved before [1] or this paper" is garbled; §0.8's "No `.lean` formalisation of Cameron–Liebler classes exists" sits oddly beside the author's own Lean-core preprints [Bcoll], [B25].
- The supplement README's "Section 9 of the paper" for the search record (now §10) is not in the errata.
- The docstring of `indep_bd.py` has "LRP branching".

**F16 (informational) — §9.1.** "The Lean core passed the battery of layers 1–9" should carry the qualifier given in §9.6: layer 8 certifies 48 of 293, with 245 unresolved or invalid. No `namecheck.py` output is in the records supplied, although §9.1 and the statement sheet rely on it.

**F17 (informational) — §7, code detail not in the prose.** `census.py` re-verifies every solution on all translates through `check_class`; this strengthens the enumeration and could be stated. `pgm.solve` also skips residues failing an integrality test that is vacuous here, since q+1 divides v. No correction needed.

**F18 (informational) — Remark 8.4.** "(the case q=3 … is not asserted here)": the triage records that at q=3 the exchanged class is a complement of a Bruen–Drudge class. Saying so is more informative than "not asserted".

**F19 (informational) — acknowledgements versus supplement README.** "The author reviewed the paper, checked each numbered statement … by hand" stands beside the shipped README's "read only by their (AI) author". Errata §16 records this; §11 could say it in one clause.

**Checked, no issue:**

- **(A) Mathematics.** Lemma 3.1 (sign, q≡−1 mod r, the vacuous parenthetical); Theorem 1.2(a),(b) and the C/C₀ consequences; Lemma 3.2 (lift of order r, centraliser, uniqueness, conjugacy; no Zsigmondy exception at n=4); Corollary 1.3(a)–(c), including q=2 and both q-lists (Fermat primes; 3,5,9,11,19,25,29 verified, 7,13,17,23,27 excluded); the §4 model and equation (3); Lemmas 4.1 and 4.2 (κ≠0, at most two points, the choice of b); equation (4); Lemma 5.1 (four-line count 2Σu=2q); Lemma 5.2 (norm sum −η(N(z))); Lemma 5.3 (count (q−1)/2); Lemma 5.4; equation (5) and Theorem 1.4; Lemma 6.1 (c₃); Lemma 6.2 (A=2(q+1)q², T bound, ½(A−T)≥(q+1)²); Lemma 6.3; Theorem 1.1 including distinctness; Remark 8.1 (identity and the cancellation by (P5)); Remark 8.4 (all six point counts; coincidence only at q=3); residues in Problem 8.2 ({0,1,7,8} at q=13, {4,5} at q=7).
- **(B) Prose versus code and logs.** Every §7 sentence agrees with the shipped programs and logs: q+2 normalised solutions with the split 2 Bruen–Drudge and q complements; 4(q+1) for q≤19; no modular filter for q≤11; T-patterns (q+1)² for q≤29; relaxed q≤9; 12579 at q=5; 30 odd prime powers ≤101 and rank for 13; `bd_check` 2(q+1) each; the `full.log` gap and its re-run; the subgroup and middle-parameter sentences; 839 s and 1062 s.
- **(C) Verification record.** 58/58 hashes, the 14.5 s quick check, `ALL_STAGES_PASS` on both machines, the independent program's scope (prime q=3,5,7; identification external) and the controls agree with `REPRO.md`, `negctl.log` and the comparison files, apart from F8 and F9.
- **(D) Numbers and apparatus.** Twenty numbered statements, equations (1)–(5), sections 1–11 and 9.1–9.6: no duplicate numbers; every internal reference resolves. `NUMBERS.md` agrees with the logs, including 323, 184, 139 and 80 prime-power counts and the Check.lean count of 101, the bridge count of 49 and the gate total of 150.
- **(E) Prior art.** §10 counts match `SCOUT.md`. The "what is claimed" sentence matches the NONE-FOUND contribution rows. Theorem 1.2's split attribution (part (a) to [Bcoll, Theorem 6.5]; Corollary 6.6 for the involution; part (b) elementary, overlapping Theorem 6.2 for prime order) is accurate. Coverage limits are stated.
- **(F) Presentation.** All 19 references are cited and all citations resolve. Spelling is British. The abstract is within length and has no citation (but see F6).
- **(G) Limits.** §11 states what is and is not proved, that CP-SAT is uncertified, and that the companion preprints are not peer reviewed; subject to F3–F5 for the Lean scope.