**Verdict: minor revision**

The printed proofs establish the main theorems for the stated range of \(q\), but several discrepancies remain between the computational verification claims, the deposited programs and the supporting records.

1. **F1 (informational) — §2, preliminaries and equations (1)–(2).** Checked (P1)–(P6). In particular, \(MM^\top=(q^2+q)I+J\), the weight formula, the common residue, and the sign in (1) are correct. The revised tangent-count argument in (P3) gives \(N_+=N_-=q(q^2+1)/2\). The Radon inversion and quadratic-character identities have the required hypotheses. No issue.

2. **F2 (minor) — §2, (P3).** The sentence beginning “With \(c=\tfrac12\mathbf1_Q+\cdots\)” combines the construction, a character-sum assertion, an external enumeration of tangents, transitivity and a double count in one sentence. Split it into the verification of the characteristic vector and the calculation of the parameter. Alternatively, the same equal-split assertion follows immediately from the anisotropic binary quadratic form on \(P^\perp/P\) at a point \(P\in Q\). The present argument is correct but unnecessarily difficult to inspect.

3. **F3 (informational) — §3, Lemma 3.1 and Theorem 1.2.** Checked the congruence:
   \[
   0\equiv x-\rho+q\chi_{\mathcal L}(\ell)
   \quad\Longrightarrow\quad
   q\chi_{\mathcal L}(\ell)\equiv\rho-x
   \quad\Longrightarrow\quad
   \chi_{\mathcal L}(\ell)\equiv x-\rho\pmod r.
   \]
   The spread argument, semiregularity, divisibility and the even/odd consequences are correct. The parenthetical concerning \(r=2\) in the supplied account of [Bcoll, Theorem 6.5] is redundant under \(r\mid q+1\).

4. **F4 (informational) — §3, Lemma 3.2 and Corollary 1.3.** Checked the primitive-divisor argument, scalar adjustment of the lift, projective centraliser, irreducibility, uniqueness of the Singer cycle and conjugacy of the subgroups. The Zsigmondy exceptions do not arise. Both applications of Cauchy's theorem are valid, including \(q=2\). The listed odd prime powers give \(5,13,41,61,181,313,421\), respectively, and the even list is correctly qualified as the known cases.

5. **F5 (informational) — §4, model and Lemma 4.1.** Checked the norm quotients, ray sizes, involution, square classes, equation (3), the two spread-line bijections and the nondegeneracy and point count of \(\Phi_d\). Independence of \(s,t\) gives the asserted distinct ray multiplicities. The \(q+1\) transversals through a fixed endpoint exhaust its tangents to the corresponding quadric. Equation (4) follows. No issue.

6. **F6 (informational) — §4, Lemma 4.2.** The parameter map is injective and \(F\)-linear; multiplication of \(\alpha\) by \(a_0\) exchanges rays. The trace equation has the stated coefficient \(\kappa=\beta s+\beta^qt^q\). Its vanishing would force \(\mathrm N(s/t)=1\), contradicting nonsquareness. The bound of two points per direction and the scaling construction in (iii) are correct.

7. **F7 (informational) — §5, Lemmas 5.1–5.4.** Checked the four-line multiplicity count, both affine-line identities, the norm-character sum on an affine line, the two-side argument, and the count over the \(q-1\) parallel lines. Two exceptional directions would force a product character to be constant on more directions than (P5) permits. The empty-set case gives both \(u^-=0\) and an everywhere odd difference. No issue.

8. **F8 (informational) — §5, Theorem 1.4.** The affine-line sums of the two functions compared by Radon inversion agree for all three cases, including lines through zero. Equation (5) has the correct sign and normalisation. The identification of the zero set, the uniqueness relative to the chosen form and the characteristic-vector consequences are valid. The interchange of the two spread lines handles \(o\in P_1\).

9. **F9 (informational) — §6, Lemma 6.1.** Checked that \(k^+(d)\) is even precisely at \(o\), giving
   \[
   \chi_{\mathcal L}(\ell)\equiv (q+1)/2+[o\in Y]+x-\rho\pmod2.
   \]
   The two spread lines supply the claimed equations for \(P_0,P_1\). No issue.

10. **F10 (informational) — §6, Lemma 6.2.** Checked the second-moment calculation independently. The \(2(q+1)\) diagonal and opposite pairs contribute \(2(q+1)(q^2-1)\) to \(A\) and \(-2(q+1)\) to \(T\). The remaining pairs contribute \(2(q+1)\) to \(A\). The three-root polynomial meets the stated Weil-bound hypotheses, and there are \((q+1)(q-1)\) remaining ordered pairs. Consequently
    \[
    \frac{A-T}{2}\ge
    (q+1)\bigl(q^2+1-q(q-1)\bigr)=(q+1)^2.
    \]
    The exclusion of \(1,\eta_L\) ensures \(\mathcal S(0)=0\). No issue.

11. **F11 (informational) — §6, Lemma 6.3 and Theorem 1.1.** The character-space argument uses the multiplicity-free regular representation correctly. Each direction contributes twice to \(\mathcal S(z)\), as required. Both candidate functions \(w_*\) have the stipulated sums, and the resulting two characteristic-vector identities recover exactly the stated classes. The zero set of the weight difference distinguishes different quadrics, and the tangent and secant intersections distinguish the four classes for a fixed quadric.

12. **F12 (informational) — §§3–6, exceptional parameters.** Checked the potentially exceptional cases \(q=3,5,9,25\), characteristic \(3\), odd squares and \(q\equiv1\pmod4\). No step requires \(-1\) to be a nonsquare of \(F\); its being a square of \(L\) is sufficient where used. No additional restriction on \(q\) is needed.

13. **F13 (informational) — Remark 6.4.** The exact script and its log give the admissible-character totals \([32,32]\) at \(q=3\) and \([48,144,144,48]\) at \(q=5\), consistent with the FFT log and the stated bounds \(16,36\). The distinction between deriving (5) and deriving the geometric conclusion of Theorem 1.4(b) is now accurate.

14. **F14 (informational) — Remark 8.1.** Checked the difference identity and the sign
    \[
    \vartheta(\langle s\rangle)
      =\varepsilon_o(-1)^{\varphi(s)+\varphi(s_o)}\eta(-a_o(s)).
    \]
    Changing the ray of \(s\) outside \(o\) changes both relevant signs, so the product depends only on its direction. The spanning implication follows by subtracting the specified multiple of \(\delta_o\) and fixing the remaining constant by the total sum. A modular rank deficiency is correctly distinguished from a rational rank deficiency. The full superseded rank logs are not included in the supplied review material, so their reported contents cannot be independently checked here.

15. **F15 (minor) — Remark 8.4 and `STATEMENT_SHEET.md`.** “The group is needed in the last step” is broader than what the counterexample establishes. It disproves sufficiency of \(\mathcal L\cap\mathrm{Tan}(Q)=T^\varepsilon(Q)\), not necessarily sufficiency of the conjunction of all assertions of Theorem 1.4(b), which also includes the symmetric-difference requirement. The statement sheet likewise says “the condition of Theorem 1.4(b)”. Replace both descriptions by “the prescribed tangent intersection alone is insufficient”. The exchange, the corrected point counts and the restriction to odd \(q>3\) are otherwise valid.

16. **F16 (informational) — Problems 8.2–8.3.** Checked the subgroup orders, parameter divisibilities, modular exclusions and complementary parameters. At \(q=13,x=85\) the allowed residues modulo \(14\) are indeed \(0,1,7,8\); at \(q=7,x=25\) the allowed residues modulo \(8\) are \(4,5\). Complementation acts by \(\rho\mapsto1-\rho\). The distinction between [B25]'s classification up to equivalence and the fixed-subgroup exclusion search is necessary and is present.

17. **F17 (informational) — §7, `pgm.py`, `census.py`, finite-field programs.** The Singer construction, base-line reduction, orbit-pattern equations, modular filter, bounds, total-weight constraint and rotation normalisation agree with the prose. The optional quadratic identity follows from
    \[
    (q^2+q)\sum_Pc(P)^2+x^2=x(q^2+q+1).
    \]
    The finite-field table construction and coordinate arithmetic are consistent with the ranges used. No mathematical modelling defect found.

18. **F18 (minor) — §7, exhaustive enumeration.** The explanation “the \(2(q+1)\) rotations are pairwise distinct as \(S/C_0\) acts regularly on the rays” is insufficient by itself: a regular permutation group on coordinates can preserve a nonconstant periodic vector. Here the conclusion follows because a stabilising rotation must preserve the unique distinguished direction, so it is either the identity or the ray-exchanging involution, and the latter reverses the tangent sign. Add this argument explicitly, or invoke Theorem 1.2 to identify the stabiliser in \(S\) as exactly \(C_0\).

19. **F19 (informational) — §7, enumeration numbers.** The supplied logs support \(q+2\) normalised solutions at all 13 odd prime powers through \(31\), \(4(q+1)\) unnormalised solutions through \(19\), and the unfiltered counts through \(11\). The multiplicities of the maximum are two for a Bruen–Drudge class and \(q\) for its complement. The reported \(839\) and \(1062\) seconds agree with the two rounded running times. The incomplete unnormalised \(q=23\) block is correctly excluded.

20. **F20 (informational) — §7, `parts.py` and `relaxed.py`.** The revised description correctly distinguishes patterns from line orbits and places spread lines in `Y`, notwithstanding the stale `parts.py` docstring. The `T` counts through \(29\), relaxed counts through \(9\), and \(12579\) normalised `Y` solutions at \(q=5\) agree with the logs. The latter count is below the `parts.py` solution cap of \(20000\).

21. **F21 (minor) — §7, identities bullet.** “The sums of (P5) were tested” remains too general. `identities.py` item (T4) tests the weighted sum for sampled linear forms and its special case with \(\alpha=0\); it does not separately check the unweighted sum \(\sum_{\mu\in F}\eta(\alpha+\mu\beta)=0\) or the projective direction-count assertion. Replace the phrase by “sampled instances of the weighted character-sum identity in (P5), together with its \(\alpha=0\) variant”.

22. **F22 (informational) — §7, `structure_check.py`, `jlines.py`, `bd_check.py`.** The revised sampling and iteration descriptions are accurate: 60 and 40 random pairs, respectively, in the relevant programs; \(q(q^2+q)\) non-spread iterations rather than that many distinct lines; and a separate spread assertion. The residue test is not implemented. The full checks of (5), the special tangent intersection and the two forms of \(w\), with the sampled general transversal test, agree with the code and logs. Each case occurs \(2(q+1)\) times through \(q=11\).

23. **F23 (informational) — §7, `yspan.py`.** Checked all 30 logged odd prime powers through \(101\), the exceptional quadratic-character correction, the restriction on the lower-bound test, and the 13 numerical full-rank results through \(31\). The code uses a subset of direction sets and their rotations and omits the rank result from its final `PASS` expression; the paper now states both limitations.

24. **F24 (informational) — §7, other subgroups.** The shipped `full.log` contains 15 rather than 18 entries. Both comparison reports record the three missing \(q=3,7,9\) blocks as added with `INFEASIBLE` outcomes. The supplied subgroup logs, comparison summaries and modular calculation agree with the parameter lists. The unfinished middle-parameter cases are distinguished from the single completed \(q=7\) exclusion run.

25. **F25 (minor) — §9.2, field-table reproduction.** The deposited `run_suite.sh` prebuild list yields **58 distinct** pairs \((p,n)\), whereas both `machine_a_compare.txt` and `machine_b_compare.txt` report `tables 56`. Indeed, the 31 listed prime powers initially give 62 entries, with four repeated pairs. The comparator accepts either count, masking a difference between the current driver and the recorded executions. The difference is consistent with omitting the two \(p=2\) tables from an earlier prebuild list. Identify the actual executed driver revision and explain whether those two tables were generated on demand, or rerun the corrected prebuild and deposit its output.

26. **F26 (minor) — §9.2, comparison claims.** “The comparator's clean-status check (no error token in any log) and the line-by-line comparison are what certify the logs” overstates the implementation. The comparator does not inspect every log, does not require the driver's `SUITE_DONE` marker, and does not apply its general error-token scan to every specially handled stage. It compares normalised multisets rather than ordered lines. Replace “certify” by “check agreement of the retained outputs” and restrict “any log” to the logs actually scanned.

27. **F27 (minor) — §9.2, `compare_logs.py`.** The whitelist for `small.log` permits the new \(q=7,x=25\) lines but does not require them. The comparison can therefore pass without the specifically reported extra two-solution block. Similarly, the added group-\(C\) blocks are checked for an `INFEASIBLE` substring on an \(x\)-line, not for the expected numerical \(x\). Require the expected extra records explicitly, including their parameters and solution counts, if the comparator is intended to validate those additions.

28. **F28 (minor) — §9.2, `REPRO.md` §5 and `STATEMENT_SHEET.md`.** “Every finite result claimed in §7 is reproduced on both machines” is false for the newly reported \(q=7,x=25,\rho=5\) exclusion result, which appears only on machine A. The statement sheet's blanket two-machine description has the same problem. Qualify both records with the heavy-run exception already given in the paper.

29. **F29 (minor) — §§7, 9.5, `pgm.solve`.** The disclosed aggregate-status problem is real: an unhandled solver status can leave `INFEASIBLE` or an earlier `OPTIMAL` unchanged. A comparator scanning printed logs cannot detect a status suppressed by the wrapper. The archived version may be retained verbatim, but provide a separate corrected reproduction wrapper which records each residue's returned status, rejects unexpected statuses, and requires exhaustive termination for the enumeration claims. Otherwise describe the counts as reported complete by the shipped wrapper, subject to this additional limitation.

30. **F30 (informational) — §9.2, checksums and quick check.** The archive counts \(66=59+7\) and 58 listed checksums are internally consistent; both supplied comparison summaries report `sha 58 ok 0 failed`. `run_check.sh` does indeed exit successfully after printing its final `FAIL` message in the ordinary failed-check branch. The printed-token qualification is necessary. The original archive, checksum manifest, individual checksum outputs and local quick-check transcript are not supplied here, so the underlying executions and hashes cannot be independently authenticated from these excerpts.

31. **F31 (informational) — §9.3, independent implementation.** The alternative construction and orbit-incidence formulation are mathematically correct. The recursion branches on both values even when an LP solution is integral, so finding one integral feasible point does not by itself terminate the search of its node. The rational nullspace checks validate accepted solutions, not numerical infeasibility pruning. The three logs support 18, 26 and 34 total solutions and respectively 16, 24 and 32 nontrivial solutions. The prime-\(q\) restriction and lack of independent geometric identification are correctly disclosed.

32. **F32 (minor) — §9.4, `negctl.py`.** The witness control assumes `found == kexp` if the shortened exclusion model returns a solution. The construction establishes that the chosen witness is feasible, not that no other, previously unknown solution is feasible. Such an assertion would reject a potentially significant discovery. Check the returned vector against the shortened model and classify it as the witness or a different solution; assert witness uniqueness only after an exhaustive result. The recorded `UNKNOWN` run did not reach this branch.

33. **F33 (informational) — §9.4, controls.** The recorded positive base-line counts \(16,36\) are correctly distinguished from the class sizes \(65,403\). The tamper test, equal quadratic-option counts, two normalised witnesses among the 16 residue-5 classes, 570 pattern rows, and the failure of `droplast` to free a normalised known class agree with the supplied programs and log. Neither short `UNKNOWN` run establishes infeasibility, as the paper acknowledges.

34. **F34 (minor) — `LAYER14.md`, rows 2 and 26–27.** Row 2 still says “`bd_check.py` (d): every \(\ell(s,t)\) has \(u\)-sum 0 or \(q\)”. That is the mathematical assertion, not the extent of the direct test in (d), which samples `other[::3]` outside the special direction. Rows 26–27 also make unqualified agreement claims despite the exceptions in the reproduction record. Bring these audit rows into line with §§7 and 9.

35. **F35 (minor) — `STATEMENT_SHEET.md`, Lemma 3.1.** The short statement “\(g\) fixes every line of a spread …” omits the essential hypothesis that \(g\) stabilises \(\mathcal L\). Without it the conclusion is false. Restore the hypothesis in the sheet; it is present in the printed lemma and the gate.

36. **F36 (minor) — `GATE.md`, dependency column.** C1 does not list C6 although Lemma 3.2 is used to reduce the arbitrary cyclic subgroup to \(C_0\). C4 does not list C2 or C22 although the proof uses Theorem 1.2 and the weight, residue, character and Radon preliminaries. Correct the dependency inventory by concordance without rewriting the historical signed verdicts.

37. **F37 (informational) — Internal numbered-result inventory.** The 20 printed results are Theorems 1.1, 1.2, 1.4; Corollary 1.3; Lemmas 3.1–3.2, 4.1–4.2, 5.1–5.4, 6.1–6.3; Remarks 6.4, 8.1, 8.4; and Problems 8.2–8.3. Each occurs once and has a corresponding statement-sheet entry. No duplicate or unresolved printed result number found.

38. **F38 (informational) — Internal cross-reference inventory.** The other numbered targets are §§1–11, §§9.1–9.6, preliminaries (P1)–(P6), and equations (1) residue, (2) Bruen–Drudge incidence identities, (3) norm decomposition, (4) transversal equation, (5) odd weight component. The printed internal references to these and to the result inventory resolve. The old theorem labels in the archived `bd_check.py` and the draft's old §9 search reference are explicitly identified as historical. No stale mathematical cross-reference found in the current paper.

39. **F39 (informational) — `NUMBERS.md` and §§1–9.** The mathematical counts, prime lists, enumeration ranges, orbit-pattern statistics, exact small character sums, solution distributions, subgroup parameters and reported control counts agree with the supplied numerical summaries and logs where available. The field-table prebuild discrepancy is recorded separately in F25. The superseded \(q<2000\) rank results and individual reproduction timings beyond the supplied summaries remain documentary rather than independently verifiable here.

40. **F40 (informational) — §§1, 10, attribution and novelty.** The current attribution of Theorem 1.2 agrees with the gate concordance and the supplied [Bcoll] extracts: part (a) follows from Theorem 6.5, the odd-\(q\) involution consequence is Corollary 6.6, and the general subgroup divisibility argument is not the same statement as the prime-order Theorem 6.2. The claimed contribution list is exactly the intended subset C1, C4, C7–C17 of the `NONE-FOUND` rows, not literally every `NONE-FOUND` row. The omitted elementary lemma, superseded computation, questions and search record are explicitly distinguished. No priority overclaim found.

41. **F41 (minor) — `GATE.md`, timing concordance.** The sentence “the claim sheet was drafted at 02:50Z, while the reproduction was still running” conflicts with the stated reproduction start at 02:56Z. The same paragraph explains that the C17 reliance cell was actually written at 03:05–03:10Z. Distinguish the initial claim freeze, subsequent addition of prospective evidence locators and completion of the verdicts. As written, the timing explanation is internally inconsistent.

42. **F42 (informational) — §10, search record and references.** The reported search counts and stated exclusions agree with `SCOUT.md`. The qualification “not found in the records actually inspected” is appropriate given the missing theses, unread full text of [BD99], unqueried bibliographic databases and partial inspection of topical results. The reference keys in the printed text resolve to bibliography entries, and the entries are cited. The raw search responses and external full texts are not supplied for independent verification of the bibliographic or historical claims.

43. **F43 (minor) — §9.1 and `SUPPLEMENT_ERRATA.md` §16.** The paper correctly describes the automated reviews as not mutually independent, but the errata still calls them “four independent model reviews”. Replace this by “four automated model reviews from three vendor families”. Also distinguish four reviewing models from the multiple recorded rounds of review.

44. **F44 (minor) — Title block and acknowledgements.** The literal no-version-token requirement conflicts with the retained “Final version” heading and the `frozen_revision_r9.txt` pin. The opening AI sentence also refers to writing Lean proofs before the scope sentence disclaims any for this paper. The supplied house-format explanation accounts for both choices, but they cannot simultaneously be described as satisfying an unconditional no-version-token and paper-specific Lean wording rule. Record the house-rule exception explicitly in the format audit. No change to the mathematical verification standard is needed.

45. **F45 (informational) — Abstract, notation and general presentation.** The abstract falls within the requested 100–350-word range, contains no citations, and gives the correct mathematical and computational scope. British spelling is generally consistent; no identifying machine or host names occur in the paper. The use of \(\Phi\) for quadratic forms and \(\omega\) for the extension-field element resolves the earlier substantive notation clashes. No issue.

46. **F46 (informational) — §§9.5–9.6 and 11.** The central results are proved by prose arguments, not by numerical enumeration or Lean. The distinction between finite confirmations, uncertified solver outcomes, incomplete subgroup searches and the mathematical classification is explicit. The two companion preprints are identified as not peer reviewed. The absence of a Lean formalisation is not a gap in the proof. No additional mathematical verification requirement arises from it.