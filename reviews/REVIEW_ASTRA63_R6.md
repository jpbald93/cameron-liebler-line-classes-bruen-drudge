**Verdict: minor revision** — The proofs of the main classification and the special-quadric theorem are mathematically sound, but several claims in the computational verification record exceed what the supplied programs or records establish, and some internal inconsistencies remain.

1. **F1 (informational) — Scope of verification.** Checked the supplied mathematical text, program sources, selected logs, comparison reports and accompanying records. The underlying archives, complete machine-output directories, actual checksum manifests, frozen-revision files, raw literature-search responses and external publications are not all included. The conclusions below distinguish inspection of the supplied evidence from an independent execution of the programs or authentication of the external records.

2. **F2 (informational) — §§1–2, definitions and (P1)–(P2).** Checked the row-space characterisation, class size, complement parameter, invertibility of \(MM^\top\), uniqueness and transformation of the weights, the point–plane residue argument and equation (1). In particular,
   \[
   \sum_{P\in\ell}n_P=(q+1)x+q(q+1)\chi_{\mathcal L}(\ell),
   \]
   giving exactly the printed equation (1). No issue.

3. **F3 (minor) — §2, (P3).** The inference from “at a point \(P\in Q\) the \(q+1\) tangents split” to the equal division of *all* off-quadric points omits a counting step. The tangents at one point cover only the off-quadric points of its tangent plane. Add that the remaining off-quadric points are partitioned by the secants through \(P\), each of which has equal numbers of both signs. Alternatively, sum the signed line sums over all lines through \(P\). The conclusion and equation (2) are correct.

4. **F4 (informational) — §2, (P4)–(P6).** Checked the Radon inversion formula over the rationals, both quadratic-character identities, the square/non-square count for the product of independent forms, and the stated version of the multiplicative-character Weil bound. The hypotheses required in the subsequent applications are satisfied.

5. **F5 (informational) — §3, Lemma 3.1.** The congruence is correct:
   \[
   0\equiv x-\rho+q\chi_{\mathcal L}(\ell)
   \quad\Longrightarrow\quad
   \chi_{\mathcal L}(\ell)\equiv x-\rho\pmod r.
   \]
   This distinguishes the two Boolean values even for \(r=2\). The omitted parenthetical from [Bcoll, Theorem 6.5] is indeed redundant under \(r\mid q+1\), according to the supplied quotation. No issue.

6. **F6 (informational) — §3, Theorem 1.2.** Checked both gcd cases. In (a) cyclicity places the order-\(r\) subgroup in \(K_0\); in (b) the action on the spread factors through the regular action of \(S/K_0\). The divisibility of \(x\), the exclusion of \(C\), the proper-subgroup conclusion for even \(q\), and the \(C_0\) conclusion for odd \(q\) follow. No issue.

7. **F7 (minor) — §1, torus paragraph.** The phrase “the two skew lines \(a,a'\) of \(\Sigma\) defined in §4” refers to a construction made only after imposing odd characteristic. The torus statement itself holds in even characteristic as well, using the coordinate lines of \(L\oplus L\). Define these lines directly as \(\mathrm{PG}(L\oplus0)\) and \(\mathrm{PG}(0\oplus L)\), noting their identification with \(a,a'\) in the odd-characteristic model. The order \((q+1)^2\) and the diagonal-kernel argument are correct.

8. **F8 (informational) — §3, Lemma 3.2.** Checked the primitive-divisor argument, including Zsigmondy's theorem for exponent \(4\), the order-\(r\) lift, elimination of the scalar in the projective centraliser, irreducibility, the field centraliser and uniqueness of the containing Singer cycle. For odd \(q\), the primitive divisor is odd and divides \((q^2+1)/2\). The conjugacy conclusion follows. No issue.

9. **F9 (informational) — §§1 and 3, Corollary 1.3.** Checked (a)–(c), including the Cauchy arguments and the converse in (c) via projective equivalence of elliptic quadrics. The four listed even cases give primes \(5,17,257,65537\), respectively; the listed odd cases give \(5,13,41,61,181,313,421\), respectively. The qualification “known cases” is appropriate. The case \(q=2\) presents no exception.

10. **F10 (informational) — §4, field model.** Checked the norm descriptions of \(C,C_0\), the involution \(\sigma\), the quotient by \((F^*)^2\), ray and direction cardinalities, the two square classes in \(L\), the choice of \(\omega\), nonsquareness of \(e=\omega^2\), equation (3), and the bijections from the two spread lines. These arguments do not require \(q\) to be prime or \(q\equiv3\pmod4\).

11. **F11 (informational) — §4, Lemma 4.1.** The ray multiplicities, distinctness of the relevant rays, nondegeneracy of \(a_d\circ\nu\), quadric cardinality and ellipticity are correct. The \(q+1\) different joins through a fixed point of \(a\) exhaust its tangent pencil, and the corresponding assertion for \(a'\) follows identically. No issue.

12. **F12 (informational) — §4, Lemma 4.2.** Checked all three parts. In (ii), \(\kappa=0\) would imply \(\mathrm N(s/t)=1\), inconsistent with nonsquareness; the equation \(\gamma^2=-\kappa/\kappa^q\) and the two-ray pairing are correct. In (iii), \((l/l')^2=-es/t\) and \(\nu(b)=s/l^2\) give precisely the required coefficients. No issue.

13. **F13 (informational) — §§4–5, equation (4) and Lemma 5.1.** Checked the weight scaling, \(\sum_r u(r)=q\), the integral translate furnished by (P2), the parity constant \(c_0\), and the four-line argument. The four equations account for every ray with multiplicity two, including the endpoint rays. The conclusion about the location of \(O\) follows.

14. **F14 (informational) — §5, Lemmas 5.2–5.3.** Both affine-line identities are correct. Multiplication by nonzero squares is transitive on the parallel lines of a fixed side. The completed-square calculation gives a character sum of absolute value one, so every affine line not through zero contains both square types. Counting the \(q-1\) parallel lines in Lemma 5.3 gives exactly \((q-1)/2\) selected lines. No issue.

15. **F15 (informational) — §5, Lemma 5.4 and Theorem 1.4.** The independent-linear-form contradiction excludes two exceptional directions. If \(O=\varnothing\), the vanishing of all affine-line sums of \(u^-\) contradicts its odd integral values. For \(O=\{o\}\), the comparison function has exactly the claimed sums in every direction, including lines through zero. Equation (5), both parts of Theorem 1.4 and uniqueness of the quadric and sign follow. No issue.

16. **F16 (informational) — §6, Lemma 6.1.** The parity computation is correct:
   \[
   \sum_{d\in Y}k^+(d)\equiv (q+1)/2-[o\in Y]\pmod2.
   \]
   This yields the printed \(c_3\) and applies to \(a,a'\) as well as the lines obtained in Lemma 4.2. No issue.

17. **F17 (informational) — §6, Lemma 6.2.** Checked the expansion of the second moment and the exceptional pairs \(\gamma'=\pm\gamma\). The off-diagonal contribution to \(A\) is \(2(q+1)\), not zero, as correctly printed. There are \((q+1)(q-1)\) off-diagonal pairs. The three-root polynomial satisfies the non-power hypothesis of (P6), giving the required \(2q\) bound. Consequently
   \[
   A=2(q+1)q^2,\qquad
   T\le-2(q+1)+2q(q+1)(q-1),
   \]
   and, since \(\mathcal S(0)=0\),
   \[
   \frac{A-T}{2}\ge(q+1)(q^2+1-q(q-1))=(q+1)^2.
   \]
   No arithmetic or character-theoretic gap was found.

18. **F18 (informational) — §6, Lemma 6.3 and Theorem 1.1.** The invariant-subspace argument is valid for the regular representation of the cyclic direction group. The exceptional characters are handled separately and the factor \(\mathcal S(z)/2\) is correct. Orthogonality determines \(w\) uniquely; the two candidate functions yield the asserted sums of characteristic vectors. The second case is the complement of \(\mathrm{BD}^{-\varepsilon}(Q)\). Recovery of the quadric and the tangent and secant choices establishes distinctness of all \(4(q+1)\) classes.

19. **F19 (informational) — §6, Remark 6.4 and edge cases.** The exact cyclotomic script and its supplied output give the admissible-character sums \(32,32\) for \(q=3\) and \(48,144,144,48\) for \(q=5\). The respective bounds are \(16\) and \(36\). The distinction between the restricted-line derivation of (5) and the full geometric conclusion is correct. No exceptional failure was found at \(q=3,5,9,25\), in characteristic three, for odd squares, or for \(q\equiv1\pmod4\).

20. **F20 (informational) — §8, Remark 8.1.** Checked the difference identity, including the cancellation for \(\langle s\rangle\ne o\), the term \(q\,u^-(t)\) for \(\langle s\rangle=o\), and the sign
   \[
   \vartheta(\langle s\rangle)=
   \varepsilon_o(-1)^{\varphi(s)+\varphi(s_o)}\eta(-a_o(s)).
   \]
   Changing the ray of \(s\) reverses both variable sign factors, so this is direction-dependent as claimed. The conditional spanning argument is correct. A modular rank deficiency alone does not establish rational rank deficiency; the current qualification is appropriate.

21. **F21 (minor) — §8, Remark 8.1, computational evidence.** “For all odd prime powers \(q<2000\) a spanning pair exists” rests on the superseded computation. The supplied records give aggregate counts and exceptional indices but not the actual superseded program and complete rank logs. The numbers of odd prime powers, \(323\) below \(2000\) and \(80\) through \(349\), are consistent. Ensure that the advertised superseded files and the primes used are accessible in the final deposit. The present review cannot independently confirm those rank results from the supplied excerpts.

22. **F22 (informational) — §8, Problems 8.2–8.3.** Checked the modular equality and complementary residues. At \(q=13,x=85\) the residues are \(0,1,7,8\), with representatives \(0,8\) up to complementation; the known classes have residues \(7,8\). At \(q=7,x=25\) the residues are \(4,5\). The stated modular exclusions for the proper subgroups agree with direct substitution. For \(q=8\), the remaining order-five parameters \(20,25\) and their complements are correctly identified.

23. **F23 (informational) — §8, Remark 8.4.** The exchanged sets are precisely the \(q^2\) secants through \(R\) outside \(\pi\) and the \(q^2\) external lines in \(\pi\) avoiding \(R\). The characteristic-vector difference and parameter are correct. The new count on \(Q\setminus\{R\}\) is \((2q^2+q-1)/2\), which differs from all six candidate counts for odd \(q>3\). The restriction at \(q=3\) is correctly stated. The example disproves sufficiency of the tangent-intersection condition, not necessarily of the entirety of Theorem 1.4(b).

24. **F24 (informational) — §7, computational model.** Checked `gftab.c`, `gf.py`, `gft.py`, `pgm.py` and `census.py` for the stated parameter ranges. The Singer-coordinate construction, \(q+1\) base lines, reduction to orbit patterns, parameter step, modular filter, bounds on \(k_i\), total-weight equation and maximum-coordinate normalisation are consistent with the mathematics. The optional quadratic constraint follows from
   \[
   (q^2+q)\sum_Pc(P)^2+x^2=x(q^2+q+1).
   \]
   No substantive modelling error was found.

25. **F25 (informational) — §7, enumeration counts.** The supplied logs support \(q+2\) normalised solutions for all 13 odd prime powers through \(31\), \(4(q+1)\) unnormalised solutions through \(19\), and unchanged counts without the modular filter through \(11\). The incomplete unnormalised \(q=23\) run is correctly excluded. The normalised count is explained by the two and \(q\) maximum positions in the respective Singer orbits; matching distributions alone would not establish identification. The reported \(839\) and \(1062\) seconds agree with the rounded times.

26. **F26 (informational) — §7, `parts.py` and `relaxed.py`.** The implementation places spread patterns in `Y`, notwithstanding the stale `parts.py` docstring. The \(T\)-only results through \(29\), relaxed results through \(9\), and \(12\,579\) normalised \(Y\)-system solutions at \(q=5\) agree with the logs. The printed dependencies on bounds, residues, normalisation and total weight are correctly distinguished from the unrestricted geometric claim.

27. **F27 (minor) — §7, identity checks; `STATEMENT_SHEET.md`.** The phrase “the sums of (P5) were tested” is broader than the implementation. `identities.py` tests the weighted character identity and its degenerate first-coefficient case in (T4); it does not separately test every assertion of (P5). Likewise (M) compares predicted and actual *ray labels*, not equality of the two field elements in equation (3). `jlines.py` compares predicted ray labels and multiplicities, not a separate evaluation of every displayed expression involving \(\gamma\). Restrict the descriptions to the actual tests, including in the equation-(3) statement-sheet row.

28. **F28 (minor) — §7, `structure_check.py`.** The parenthesis “\(q(q^2+q)\) iterations” counts non-spread iterations, not all iterations of `range(1,M)`. The latter has \(q^3+q^2+q\) iterations, of which \(q\) enter the spread branch. Write “\(q(q^2+q)\) non-spread iterations, plus \(q\) spread-line iterations”. The stated number of distinct non-spread lines and the supplied success counts are correct.

29. **F29 (informational) — §7, character sums and example checks.** `yspan.py` implements the stated nontrivial-character moment, the correction for \(\eta_L\), and the restricted lower bound. All 30 logged odd prime powers through \(101\) are present; all 13 rank rows through \(31\) report full rank. The rank calculation is floating-point and omitted from the final program `PASS` condition, as disclosed. `bd_check.py` and `jlines.py` support the example checks through \(11\), including the \(2(q+1)\)-per-case counts and the sampled transversal qualification.

30. **F30 (informational) — §7, group \(C\) and proper subgroups.** `full.log` contains exactly 15 field sizes, missing \(3,7,9\); both comparison reports register the three additional infeasible blocks. The proper-subgroup results in the printed logs agree with the stated parameters, including the distinction between modular exclusions and solver infeasibility. The \(q=13\) middle-parameter cases and \(q=8\), \(x=20,25\) remain unresolved. The \(q=7\) exclusion result is explicitly uncertified and supplemented by complementation.

31. **F31 (minor) — §7 and `SUPPLEMENT_ERRATA.md` item 14, solver statuses.** The assertion “no unexpected status occurred” is not established by the aggregate `pgm.solve` output. The wrapper silently ignores any status other than `UNKNOWN`, `FEASIBLE` and `OPTIMAL`; a `MODEL_INVALID` result can therefore leave the aggregate status `INFEASIBLE`, or preserve an earlier `OPTIMAL`. Searching the resulting log for `MODEL_INVALID` cannot detect a status the wrapper discarded. Add an explicit `INFEASIBLE` branch and raise on every other status in a separately documented verification version, or qualify the record to say only that no unexpected status was *printed*. This does not invalidate the independent prose proofs.

32. **F32 (minor) — §9.2, field-table reproduction.** The deposited `run_suite.sh` cannot produce the recorded `tables 56` from its present prebuild list. There are 31 listed field sizes, two requested extension degrees each, and four duplications: two for characteristic \(3\), one for \(5\), and one for \(7\). Thus `len(seen)` is \(62-4=58\). Both machine reports say \(56\), consistent with omitting the two characteristic-two tables from that prebuild stage. The comparator accepts either value, so `ALL_STAGES_PASS` conceals this discrepancy. State which driver was actually run and how the \(q=8\) tables were built, or reproduce the prebuild with the deposited list and update the logs.

33. **F33 (minor) — §9.2, log comparator.** “The comparator's clean-status check (no error token in any log) and the line-by-line comparison are what certify the logs” overstates the implementation. `compare_logs.py` compares normalised multisets by retained block, skips specified blocks, accepts unrelated \(q\)-blocks in several combined stages, and tests heavy logs by substring rather than exact structured status. The special `full.log` and spanning paths do not apply the general four-token scan. Replace “certify” with a description of the comparisons actually performed, and eliminate “any log”. If stronger assurance is intended, check the expected result fields and returned solver statuses explicitly.

34. **F34 (minor) — §9.2, reproduction driver.** The statement that `run_suite.sh` does not record individual job exit statuses is accurate, but its consequence should be clearer. Bare `wait`, the three-token final `grep`, and the existence of `SUITE_DONE` do not establish successful completion of each child; the comparator does not require that marker either. Record each process exit status and require successful compilation, checksum verification, table generation and expected stage completion. The already disclosed `run_check.sh` zero exit status on a printed failure should also be corrected in any maintained verification wrapper.

35. **F35 (minor) — §§9.2, 9.5; `REPRO.md` §5; `LAYER14.md`.** The record still says “Every finite result claimed in §7 is reproduced on both machines”, although the new finite \(q=7,x=25,\rho=5\) `INFEASIBLE` result appears on machine A only. Conversely, §9.5 says the unfinished proper-subgroup searches “were re-run on machine A only”, although the short \(q=8,x=20,25\) runs appear on both machines. Refer specifically to the *four heavy runs* as machine-A-only throughout. Apply the same qualification to the statement sheet and audit summaries.

36. **F36 (informational) — §9.3, independent implementation.** The orbit-incidence row-space formulation is correct. The implementation constructs its own field and complete line set, calculates an exact rational nullspace, branches on both values even when the LP solution is integral, and tests accepted vectors exactly. The supplied counts \(18,26,34\) including the trivial classes, respective line-orbit counts \(26,62,114\), and distinct pattern counts \(22,50,90\) agree with the logs. Numerical infeasibility pruning and the prime-\(q\) restriction are disclosed. The program does not independently identify the classes geometrically, as §9.3 now recognises.

37. **F37 (minor) — §9.4, negative controls.** The algebraic witness check in `negctl.py` verifies feasibility after removing one normalised witness, not infeasibility of the full exclusion model. The paper correctly distinguishes this, but the script's final `droplast` message hard-codes the interpretation and does not assert the normalisation status of `known[-1]` or check the subprocess return code. Add those assertions. The printed `UNKNOWN` statuses of 30 and 45 seconds are not positive solver validations. The ordinary and `quad` controls compare counts, not solution sets; retain “same solution counts” consistently in the supporting records.

38. **F38 (minor) — §9.1, automated-review chronology.** “The reports arrived between 11 s and 6 min after dispatch” contradicts `REVIEW_TRIAGE.md`. The supplied dispatch and completion timestamps include elapsed times of 8 min 16 s in round 1, 8 min 18 s in round 2 and 8 min 56 s in round 5. Also, “four automated reviews” is ambiguous given five completed rounds with four reviewers each. Say “four automated reviewer families over multiple rounds” and either remove the timing assertion or give the actual range for the specified completed rounds.

39. **F39 (informational) — §§9.2–9.6, other verification claims.** The count \(59=58+1\) regular files and \(66=59+7\) archive entries, the reported \(58/58\) checksum summaries, seven-step smoke test, prime-only independent verification and stated limitations are mutually consistent in the supplied summaries, subject to F1 and F32–F35. No Lean formalisation is necessary for the validity of the mathematical argument. The distinction between the analytic proof and finite computational confirmation is substantive and correct.

40. **F40 (informational) — Numbered-result inventory.** Checked the following 20 distinct labels in printed order: Theorem 1.1; Theorem 1.2; Corollary 1.3; Theorem 1.4; Lemmas 3.1, 3.2; Lemmas 4.1, 4.2; Lemmas 5.1–5.4; Lemmas 6.1–6.3; Remark 6.4; Remark 8.1; Problems 8.2, 8.3; Remark 8.4. These comprise three theorems, one corollary, eleven lemmas, three remarks and two problems. No duplicate or missing printed result number was found.

41. **F41 (informational) — Equation and cross-reference inventory.** The numbered displays are (1) residue equation, (2) the two Bruen–Drudge identities, (3) norm expansion, (4) transversal line sum, and (5) odd-part determination. The preliminary labels are (P1)–(P6). The section inventory is §§1–11, with §§9.1–9.6 as the only numbered subsections. Internal mathematical references to these displays, preliminaries, sections, numbered results and their parts resolve in the current paper. No stale mathematical result number was found in the main text.

42. **F42 (minor) — Supporting records and cross-references.** Several record-level references remain stale. `SUPPLEMENT_ERRATA.md` item 20 directs readers to `REPRO.md` §6, which does not exist; the software versions are in §2. `REVIEW_TRIAGE.md` identifies the round-4 freeze with `frozen_revision_r6.txt`. `LAYER14.md` and the final reconciliation of `LAYER15_CLAIMS.md` still attribute the wording “Theorem 1.2 is only partly new” to the final paper, which uses neutral wording instead. Correct the locators and distinguish historical quotations from the actual r6 wording.

43. **F43 (minor) — `STATEMENT_SHEET.md`, `GATE.md` and `LAYER14.md`.** Some summaries are less precise than the revised statements. In particular, the statement-sheet entry for Remark 8.4 says “the condition of Theorem 1.4(b)” rather than its tangent-intersection condition alone; the frozen C20 description speaks of “external lines through a point \(R\in Q\)”, which do not exist. The audit's shorthand “\(\mathrm{BD}^{\varepsilon}(Q)\) or its complement” can also obscure the sign reversal when \(\varepsilon\) is fixed. Add a concordance correcting these descriptions without altering the historical frozen record.

44. **F44 (informational) — §§1 and 10, prior-art classification.** The final treatment of Theorem 1.2 correctly follows the gate's *concordance*, rather than the original C2 verdict: part (a) is an application of [Bcoll, Theorem 6.5], the odd-characteristic involution consequence uses Corollary 6.6, and part (b) is proved by the spread action, overlapping Theorem 6.2 for prime order. The cited/non-cited distinction for Lemma 3.1, Corollary 1.3, Remark 8.4 and (P1)–(P6) is consistent with the supplied source descriptions.

45. **F45 (informational) — §10, novelty scope.** The contribution sentence covers C1, C4 and C7–C17. It is not literally the set of *all* `NONE-FOUND` rows: it deliberately omits C6, C18, C19 and C21, concerning elementary group theory, superseded computation, problems and the search record. This is consistent with the explicitly restricted contribution policy. The paper does not infer absolute priority from unsuccessful searches. No correction to this distinction is required.

46. **F46 (minor) — §10, literature search.** The reported numerical search counts agree with `SCOUT.md`, but a record of title inspection, partial relevance lists and repository-name or file-path searches cannot establish the contents of every returned work. The coverage limits are appropriately disclosed. Retain the qualification “in the records inspected” consistently, including in the stronger individual assertions in `SCOUT.md` that no hit treats the question. The unauthenticated or unavailable sources, particularly the two theses and the complete original construction paper, preclude an independent priority conclusion here.

47. **F47 (minor) — §10 and `GATE.md`, timing of the gate.** The front matter reports `prior_art_finished_at: 03:05:00Z`, while the verdict text was completed between 03:05 and 03:10, and the concordance acknowledges subsequent locator amendments. The same concordance describes the C17 cell both as already present in the 02:50 frozen sheet and as written at 03:05–03:10. Distinguish the freeze of the mathematical claims, completion of the searches, completion of the verdict document and later amendments. This is a provenance inconsistency, not a mathematical objection.

48. **F48 (informational) — Abstract, bibliography and presentation.** The abstract is within the specified 100–350-word range, has no citation, states the odd-characteristic classification and correctly separates the finite uncertified enumeration from the proof. All 19 bibliography keys have corresponding uses in the text, and the printed citation keys resolve. British spelling and the separation of \(F\) from \(\Phi\) are consistent. The actual bibliographic metadata and contents of publications not supplied in full have not been independently authenticated.

49. **F49 (minor) — §§5–6, notation.** The phrase “Throughout, \([E]\) denotes the indicator” appears in §6, after the notation has already been used in Lemma 5.4 and the proof of Theorem 1.4. Move the convention to §2 or the start of §5. The simultaneous use of \([z]\) for rays is distinguishable from an indicator of a proposition, but an earlier convention would remove unnecessary ambiguity.

50. **F50 (minor) — Front matter and acknowledgements.** The requested “no version token” convention conflicts with the explicit “Final version” heading and the `r1`/`r6` filenames. The supplied triage states that the house checker requires these elements. Resolve the house-rule conflict rather than claiming simultaneous compliance. Likewise, the mandated opening sentence about writing “the Lean proofs” is liable to mislead when read in isolation. If it cannot be altered, place an unambiguous paper-specific sentence immediately before the canonical paragraph stating that this manuscript contains no Lean proofs. The existing following scope sentence is factually adequate.

51. **F51 (minor) — §§9–11, status of the evidence.** “The proof-type statements rest on their printed proofs and on the identity checks” in §9.1 is inconsistent with the sharper statement in §11 that computations are not part of any proof. Replace it with “The proof-type statements rest on the printed proofs; selected identities were also checked computationally.” The distinction is important because neither repeated execution, automated review nor the LP reimplementation supplies a certificate of completeness.

52. **F52 (informational) — §11, limits and interpretation.** The current revision expressly distinguishes the uniform prose theorems, finite confirmations, uncertified solver outcomes, unresolved proper-subgroup searches, absence of Lean formalisation, and non-peer-reviewed status of the companion preprints. Subject to the record-level corrections above, no additional mathematical hypothesis, computational assumption or unacknowledged dependence on the superseded rank condition is needed for Theorems 1.1 and 1.4.