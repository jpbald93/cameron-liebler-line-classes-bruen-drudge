**Verdict: minor revision.** The mathematics of §§2–6 checks out line by line and I found no false numbered statement. The remaining defects are a missing justification in Corollary 1.3(c), imprecise wording in Theorem 1.4 and Remark 6.4, a self-contradictory acknowledgement paragraph, notational clashes, and a few overstatements in the verification record.

1. **F1 (minor) — Corollary 1.3(c), converse direction.** The proof says "conversely the stabilisers of the Bruen–Drudge classes and of their complements contain conjugates of $C_0$". This is shown only for quadrics $Q\in\mathcal Q$. A Bruen–Drudge class $\mathrm{BD}^\pm(Q)$ is defined for an arbitrary elliptic quadric $Q$. The converse therefore needs two facts:
   - $\mathrm{PGL}(4,q)$ is transitive on elliptic quadrics (and on forms up to a scalar, so on the pairs $T^\pm$ up to interchange);
   - $Q_o$ is elliptic.
   
   Without these sentences the "if" direction of (c) is only proved for the $q+1$ quadrics of one Singer pencil. Fix: add one sentence, citing [Eb85] or standard classification, that every elliptic quadric is projectively equivalent to some $Q_d$, so every Bruen–Drudge class is conjugate to some $\mathrm{BD}^\pm(Q_d)$.

2. **F2 (minor) — Theorem 1.4, statement.** The statement reads "with the defining form $\Phi=a_d\circ\nu$ fixed as in §4". At that point $d$ is unbound; the quadric is $Q_o$, so the form is $a_o\circ\nu$. Since the sign $\varepsilon$ depends on this choice, the statement should name it. Fix: write "$Q=Q_o$ with form $\Phi_o=a_o\circ\nu$, $a_o$ the linear form fixed in §4".

3. **F3 (minor) — Remark 6.4.** The remark says the derivation of (5) "uses only the lines $\ell(s,t)$, the integer translates $k$ of (P2) and the equation $\sum_r u(r)=q$". It also uses:
   - $C_0$-invariance of the weights, via the uniqueness in (P1);
   - $x=(q^2+1)/2$ from Theorem 1.2, which is what makes $\sum_r u=q$;
   - the parallel-class argument of Lemma 5.2, which needs every affine line to contain a square and a non-square.
   
   As written, the remark understates the inputs. Fix: list (P1) uniqueness and Theorem 1.2 explicitly.

4. **F4 (minor) — (P3).** The equal split of the tangents at $P\in Q$ is derived from the survey ([Ih24, §5.1.1], $|T^\pm|$) together with transitivity of $O^-(4,q)$. A direct one-line argument exists and removes the dependence on a secondary source. $\Phi$ restricted to the tangent plane $P^\perp$ has radical $P$ and induces an anisotropic binary form on $P^\perp/P$. The $q+1$ tangent lines at $P$ correspond to the points of $\mathrm{PG}(1,q)$, and an anisotropic binary form takes square and non-square values equally often, $(q+1)/2$ each. Fix: replace the parenthetical by this argument.

5. **F5 (minor) — Acknowledgements and use of AI.** The paragraph says the assistant "was used to write the Lean proofs" and "Every formalised statement is checked by the Lean kernel", in a paper with no Lean component. This contradicts §9.6 and confuses readers, even with the scope sentence. Fix: if the house checker demands the canonical text, retain it, but move the scope sentence ("no numbered result of this paper has a Lean formalisation") immediately after the first sentence. Otherwise delete the Lean clauses.

6. **F6 (minor) — Title block.** "Final version, 2026-12-28" is a version token, which the house rules exclude. The pinned record `frozen_revision_r9.txt` refers to a round whose triage row is still "(filled on dispatch)". Fix: drop "Final version", or complete the r9 row so the pin matches the record.

7. **F7 (minor) — Notation.** Several symbols are overloaded:
   - $a$ is a spread line, $a_d$ a linear form and $a_0$ an element of $L$;
   - $K$ is $\mathbb F_{q^4}$ while $K_0$ is a group;
   - $\varepsilon$ is a sign while $\varepsilon_o$ is a direction-indexed sign;
   - $\eta_0$ is a non-square while $\eta$ and $\eta_L$ are characters;
   - $\kappa$ (Lemma 4.2) collides with $\kappa_0$ (§4);
   - $\mathcal L$ (the class) sits next to $L$ (the field).
   
   Fix: rename the spread lines (e.g. $\alpha_0,\alpha_1$), the element $a_0$ (e.g. $\iota$), and the non-square $\eta_0$ (e.g. $\xi$).

8. **F8 (minor) — §9.2, comparator.** The comparator "requires the heavy-log outcomes on machine A", including `13_sub5_q7_x25_rho5_excl.log` = INFEASIBLE. Requiring the observed outcome makes the check circular for that run. It certifies that the log matches the record, not that the run is reproducible. Fix: state that this status requirement was added after the run, and that the INFEASIBLE result is single-run and uncertified, as §9.4 already says.

9. **F9 (informational) — §9.3.** The independent program is stated to find "4(q+1)+2 solutions" while the identification with $\mathrm{BD}^\pm$ is external. This is correctly qualified. The abstract's "confirmed by an exhaustive computer enumeration for $q\le31$" rests solely on CP-SAT, with independent confirmation only for $q=3,5,7$. Fix: consider adding "(independently for $q=3,5,7$)" to the abstract.

10. **F10 (informational) — §7, middle parameters.** "complementation sends $\rho$ to $1-\rho$ (so $\rho=5$ and $\rho=4$)" is correct modulo 8. Note, however, that `excl.py` imposes $k_0=\max$. This normalisation is justified only because the Singer normaliser permutes the 80 orbits cyclically and maps the 16 excluded $C_0$-classes onto one another. Fix: add this one-line justification.

Checked, no issue:
- **(A) Mathematics.**
  - Lemma 3.1: the congruence $\chi\equiv x-\rho \pmod r$ from $q\equiv-1$.
  - Theorem 1.2(a),(b): the gcd step and semiregularity on $\Sigma$; the $C$/$C_0$ consequences, using that $(q^2+1)/2$ is odd and coprime to $q+1$.
  - Lemma 3.2: lift of order $r$, the char-poly dichotomy, the centraliser.
  - Corollary 1.3 q-lists: 3, 5, 9, 11, 19, 25, 29 (and 7, 13, 17, 23, 27, 31 excluded); 2, 4, 16, 256.
  - §4 model and eq. (3).
  - Lemma 4.1: rays pairwise distinct, nondegeneracy, $q^2+1$ points, tangency.
  - Lemma 4.2: $\kappa\gamma^{-1}+\kappa^q\gamma$, $\mathrm N(s/t)$ non-square, part (iii).
  - Lemmas 5.1–5.4: the four-line count, the $\pm1$ norm sum, the count $(q-1)/2$, the (P5) contradiction, Radon inversion with the parity contradiction.
  - Theorem 1.4: all three line types.
  - Lemma 6.1 parity: $c_3\equiv(q+1)/2+x-\rho$.
  - Lemma 6.2: $A=2(q+1)q^2$, off-diagonal contribution $2(q+1)$, $T\le-2(q+1)+2q(q^2-1)$, $(A-T)/2\ge(q+1)^2$.
  - Lemma 6.3: the factor $\tfrac12 S(z)$.
  - Theorem 1.1: $w_*$ in both cases, $2\chi_{\mathrm{Ext}}+\chi_{\mathrm{Tan}}$, distinctness of the $4(q+1)$ classes.
  - Remark 8.4 values: coincidence only at $q=3$.
  - Problem 8.2 residues $\{4,5\}$ and $\{0,1,7,8\}$.
- **(B) Prose versus code.** The model, equations, $k_0=\max$, `quad`, the T/Y classification, yspan (b)–(d), bd_check (a)–(d) and excl.py match §7. All §7 numbers match the shipped logs and NUMBERS.md, with the `full.log` gap disclosed.
- **(D) Apparatus.** The 20 numbered statements, equations (1)–(5) and §§1–11 / 9.1–9.6 resolve; no duplicate or stale numbers.
- **(E) Prior art.** §10 matches GATE.md and its concordance; the "what is new" sentence matches the NONE-FOUND contribution rows; the attribution to [Bcoll] is accurate.
- **(G) Limits.** §§9.5, 9.6 and 11 state plainly what is proved, what is uncertified, and that the companion preprints are not peer reviewed.