# Singer-subgroup session (27 Dec 2026) -- working notes

Clock start: /tmp/three_start (sandbox clock only advances during tool calls).  Environment restarted once (~95 min in).

## Outcome so far
* Torus (q+1)^2 and the full cyclic group C of order q^2+1: only trivial classes.  NOT new: follows from the user's own
  Zenodo paper "Collineations of Cameron-Liebler line classes of PG(3,q)" (Thm 6.2: r | x for ord_r(q)=4; Thm 6.5/(C3): an
  element of prime order r | q+1 fixing every line of a regular spread => trivial; Cor 6.6: fixed-point-free involution =>
  trivial).  Consequence: a subgroup H of a Singer cycle with a non-trivial invariant class lies in C0 (order (q^2+1)/2, q odd)
  or in C (q even, proper), and |H| divides x.
* MAIN NEW RESULT (q odd, C0 = cyclic of order (q^2+1)/2): every non-trivial C0-invariant class is a Bruen-Drudge class of a
  quadric of the pencil, or the complement of one -- PROVED modulo a rank condition ("Spanning Lemma"), which is checked
  exactly (rank mod 1000003) by spanning.py for each q (PASS for all odd q <= 31 so far; extend).
  Independent confirmation: CP-SAT enumeration, full system, q <= 27 (census.py ... symm); two-tangent lines only (parts.py T)
  q <= 27; relaxed system (relaxed.py) q <= 9.

## Proof chain (all in the plane L = F_{q^2}; rays G = L^*/(F^*)^2; S0/S1 = rays with norm square/non-square)
1. K = L + eps L, eps^(q^2-1) = -1, e = eps^2 non-square in L; nu(l + eps l') = l^2 - e l'^2; C0-orbits of points <-> rays.
   a = PG(L), a' = PG(eps L) spread lines; transversal through <l>, <eps l'>: rays s = l^2, t = -e l'^2, and s + mu t
   (mu non-zero square) twice each.
2. u = q * weight on rays; sum over rays = q; k = (n - rho)/(q+1) integer; line: sum k = x - rho + q chi.
3. chi(s,t) = phi(s)+phi(t)+c0 mod 2 (phi = k mod 2).  Four lines (s,t),(s,eta0 t),(eta0 s,t),(eta0 s,eta0 t): exactly two in L.
   O = {directions d: phi(v_d) = phi(eta0 v_d)} lies in one norm class.
4. Affine line {t + mu s}: sum of u = (q/2)(chi(s,t)+chi(eta0 s,t)) - u^+(dir s)/2; depends only on the side of the line.
   For o in O, s on o: chi(s,t) = [eta(a_o(t)) = eps_o]  (the Bruen-Drudge half of the tangent lines of Q_o).
5. |O| <= 1 (eta(a_o a_o') cannot be constant on (q+1)/2 directions); O empty => u^- = 0 (Radon inversion) => L sigma-invariant
   => x even, contradiction with x = (q^2+1)/2 odd.  So O = {o}; u^-(v) = eps_o eta(a_o(v)).
6. w = u^+: <w, h_{o,B}> = 0 and <w - q theta'(A) delta_o, h_{A,B}> = 0 for A in P0\o, B in P1, theta'(A) = +-1.
7. Spanning Lemma (V_o + V_A = sum-zero functions) => w = q delta_o (L = Sec u T^eps = Bruen-Drudge) or
   w = 2q/(q+1) - q delta_o (L = Ext u T^eps = complement of a Bruen-Drudge class).
Remark: the Spanning Lemma is a full-rank statement about a matrix of cubic character sums (elliptic curve traces); no general
proof found.  Without it: L = BD^eps(Q_o) symmetric-difference union of Tan(Q_A), A in a set of quadrics of the class of o.

## Search record (five sources, 27 Dec 2026)
OpenAlex: (1) title/abstract "Cameron-Liebler" since 2024: 23 records read; (2) search CL + Singer cycle + cyclic + elliptic
quadric: 2; (3) works citing Bruen-Drudge 1999 (W2055915542): 66 read.  Relevant: only the user's own collineations paper
(overlap with the easy statements) and Cossidente-Pavese 2018/2019.  arXiv (web search, 2 queries; Rodgers arXiv:2006.16352
read: only the group of order q^2+q+1).  GitHub (1 query): only jpbald93 repos.  Mathlib d7415179 (26 Dec 2026): 7 terms, no
file.  Zenodo: browser not connected -> web search restricted to zenodo.org (1 query, 10 hits, all known) + OpenAlex index.
Could not read: Drudge's thesis (collectionscanada PDF failed), Zenodo search page.

## Final status (end of session)
* Spanning condition: the STRONG form (every pair) fails modulo three primes for q = 169 (A' = +-30, +-50) and q = 289
  (A' = +-30, +-70): rank q-1.  The proof only needs ONE spanning pair through o; the pair (0,2) has full rank for all 323 odd
  prime powers q < 2000 (logs/spanning_first_pair.log, spanning_first_pair_2000.log).  So the theorem "C0-invariant =>
  Bruen-Drudge or complement" holds for all odd q < 2000.  Open: spanning condition for all q (a determinant of Legendre-curve traces).
* Enumeration (CP-SAT) complete for q <= 27 (normalised), q <= 19 (unnormalised).
* Not done: subgroups of order 5 (q = 7, 8); proof of the spanning condition; q even (proper subgroups of C).

# Second session (26 December 2026, user's local date): the last step for every odd q

## The new last step (Section 6 of Draft v2) -- replaces the rank condition S(q)
* Lines tangent to no quadric (Lemma 4.2): m(l,l') = {<alpha l + alpha^q eps l'>}, alpha in L^*.  nu = alpha^2 s + alpha^(2q) t
  = N(alpha)(gamma^-1 s + gamma t), gamma = alpha^(q-1) in U (norm-one group).  alpha -> a0 alpha: same direction, other ray.
  No direction carries more than two points (kappa gamma^-1 + kappa^q gamma = 0, kappa = beta s + beta^q t^q != 0 because
  N(s/t) is a non-square).  So the line meets (q+1)/2 quadrics, each in one point of each half: direction set Y(s,t).
* Parity (Lemma 6.1): sum_{P on line} k_P = sum_{d in Y} k^+(d); k^+(d) even exactly for d = o (|O| = 1).  With (1):
  chi(line) = [o in Y] + c3 mod 2, c3 = (q+1)/2 + x - rho.  So sum_{d in Y} w(d) = q[o in Y] (c3 = 0) or q[o not in Y] (c3 = 1).
  Same for the spread lines a, a' with Y = P0, P1.
* Spanning (Lemma 6.3): the family of sets Y is invariant under L^*, so its span is a sum of character spaces of P(L).
  Character psi != 1, eta_L: sum_{d in Y(1,z)} psi(d) = S(z)/2, S(z) = sum_{gamma in U} psi(gamma^-1 + gamma z).
  A = sum_{z in L}|S|^2 = 2(q+1)q^2 (exact); T = sum eta_L(z)|S|^2 <= -2(q+1) + 2q(q+1)(q-1) (Weil, 3 roots, bound 2q per pair);
  S(0) = 0; so sum over non-squares = (A-T)/2 >= (q+1)^2 > 0.  (Lemma 6.2.)
* Hence w = w_* (q delta_o or 2q/(q+1) - q delta_o), c + c o sigma = 1_Q or 2/(q+1) - 1_Q, and with Theorem 1.4(b) the class is
  BD^eps(Q) or Ext(Q) u T^eps(Q).  Theorem 1.1 is now unconditional for all odd q.
* Checks: jlines.py (q = 3..17: line, rays, no tangent quadric; q <= 11: Lemma 6.1 on all 4(q+1) classes), yspan.py (30 odd
  prime powers q <= 101: A exact, lower bound; rank q+1 for q <= 31).  All PASS.
* Corrections while rewriting: "Problem 3" of the first plan (tangent-line condition without the group forces BD) is FALSE:
  the derived class of Gavrilyuk-Matkin-Penttila has the same tangent lines (Remark 8.4).  Corollary 1.3 restated for elements
  of PGL(4,q) via primitive prime divisors (Lemma 3.2 generalised); prime lists corrected (q even: 2, 4, 16, 256; q odd: 9 added).
  Symbols: quadratic character of L is eta_L (was chi_L), norm-one group is U (was mu), element of K^* is b (was u).

## Search record, second session (26 Dec 2026 local)
OpenAlex: title/abstract "Cameron-Liebler" since 2026-06-01: 15 records (14 the author's Zenodo records, 1 unrelated).  arXiv
(web search restricted to arxiv.org, 2 more queries): nothing on a characterisation of Bruen-Drudge by a group or on Singer
subgroups; Ihringer's survey arXiv:2411.16288 read for the list of examples with groups: no characterisation of BD, nothing on
groups of order q^2+1 or (q^2+1)/2; it cites Bamberg-Penttila 2008 for the original Cameron-Liebler question.  GitHub (web
search restricted to github.com): only jpbald93 repositories.  Mathlib 4d615969 (26 Dec 2026): cameron-liebler, singer cycle,
bruen, elliptic quadric, regular spread: no file ("tight set": 3 files, unrelated).  Zenodo (browser, own search page):
"Cameron-Liebler" 16 records, all the author's; "Bruen-Drudge": none.
Could not read: Drudge's thesis (Library and Archives Canada: the page stayed on a browser-validation screen, HTTP 403; not
bypassed), full text of Bruen-Drudge 1999 (OpenAlex has no abstract), Rodgers' thesis.

## Enumeration, second session
q = 29 (census.py 29 1 60 7000 symm): OPTIMAL, 31 = q+2 normalised solutions in 839 s (logs/enum_symm_29.log): 2 with n = 856 on
two orbits (Bruen-Drudge), 29 complements.  Enumeration now complete for q <= 29.

## Proper subgroups (Problems 8.2, 8.3), second session -- partial results only
* q = 13, subgroup of order 17 (N = 140 orbits): x = 17 INFEASIBLE (74 s), x = 34 INFEASIBLE (367 s), x = 51, 68 excluded by the
  modular equality.  x = 85: residues 0, 1, 7, 8; complement maps rho -> 1 - rho, so 0 and 8 suffice.  rho = 0: census (enumeration,
  1 worker) UNFINISHED after 3000 s, no solution.  rho = 8: excl.py (the 28 C0-invariant classes excluded) UNKNOWN after 3000 s.
* q = 7, subgroup of order 5 (N = 80), x = 25, rho = 5 (BD residue; rho = 4 is the complement): excl.py UNKNOWN after 3000 s.
  (x = 25 with a non-trivial stabiliser is settled in the author's Zenodo record 25580393 by lattice enumeration.)
* q = 8, subgroup of order 5 (N = 117): x = 5, 15, 30 excluded by the modular equality; x = 10 INFEASIBLE (62 s); x = 20
  (residues 1, 4, 7) and x = 25 (residues 3, 4) UNFINISHED (150 s per residue; x = 25 also 1500 s per residue).
* Why CP-SAT stalls: modulo p the solutions lie in the H-invariant part of the plane code (dimension 16 for q = 7, N = 80;
  27 for q = 13, N = 140), a cyclic code, so no short prefix determines a line; brute force over 7^16 is out of reach here.
  A search that uses this structure (or planes as extra variables) is the natural next attempt.
* One environment restart during the session killed the first x = 85 run; logs/sub17_q13.log therefore stops after x = 68.

q = 31 (census.py 31 1 64 2400 symm): OPTIMAL, 33 = q+2 normalised solutions in 1062 s (logs/enum_symm_31.log).
parts.py 29 1 T: OPTIMAL, 31 solutions in 719 s (logs/parts_T_29.log).  Enumeration complete for q <= 31; two-tangent lines and
spread lines alone for q <= 29.
