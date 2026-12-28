#!/usr/bin/env python3
"""Build the frozen full-remit review prompt for PaperBruenDrudge (revision r1)."""
from pathlib import Path
import hashlib, sys

ROOT = Path('/home/work/.genteam/agents/agent_r7dvtqfv8ctz/AFM/PaperBruenDrudge')
paper = (ROOT / 'PAPER.md').read_text()
sheet = (ROOT / 'STATEMENT_SHEET.md').read_text()
gate = (ROOT / 'GATE.md').read_text()
sco = (ROOT / 'SCOUT.md').read_text()
repro = (ROOT / 'REPRO.md').read_text()
nums = (ROOT / 'NUMBERS.md').read_text()
errata = (ROOT / 'SUPPLEMENT_ERRATA.md').read_text()
l13 = (ROOT / 'LAYER13_BLIND.md').read_text()
l14 = (ROOT / 'LAYER14.md').read_text()
l15 = (ROOT / 'LAYER15_CLAIMS.md').read_text()
leanstmts = (ROOT / 'records/lean_statements.txt').read_text() if (ROOT / 'records/lean_statements.txt').exists() else ''
leancheck = (ROOT / 'lean/Check.lean').read_text() if (ROOT / 'lean/Check.lean').exists() else ''
leanbridge = (ROOT / 'lean/BD/Bridge.lean').read_text() if (ROOT / 'lean/BD/Bridge.lean').exists() else ''
leanbatt = ''
for p in sorted((ROOT / 'records').glob('lean_battery/*.md')):
    leanbatt += '\n\n--- records/lean_battery/' + p.name + ' ---\n' + p.read_text()
leangate = ''
for p in sorted((ROOT / 'records').glob('lean_gate/*.log')):
    leangate += '\n\n--- records/lean_gate/' + p.name + ' ---\n' + p.read_text()[-4000:]
triage = (ROOT / 'REVIEW_TRIAGE.md').read_text()
sup = ROOT / 'supplement_unpack/cl-singer-bruen-drudge'
code = ''
for f in ('README.md', 'run_check.sh', 'code/pgm.py', 'code/census.py', 'code/parts.py', 'code/relaxed.py',
          'code/identities.py', 'code/structure_check.py', 'code/jlines.py', 'code/yspan.py',
          'code/bd_check.py', 'code/excl.py', 'code/gf.py', 'code/gft.py', 'code/gftab.c'):
    code += '\n\n--- supplement/' + f + ' ---\n' + (sup / f).read_text()
logs = ''
for f in ('logs/enum_symm_small.log', 'logs/enum_symm_19_23.log', 'logs/enum_symm_25_27.log',
          'logs/enum_symm_29.log', 'logs/enum_symm_31.log', 'logs/enum_all.log',
          'logs/enum_all_first_run.log', 'logs/enum_nomod.log', 'logs/parts_T_small.log',
          'logs/parts_T_11_27.log', 'logs/parts_T_29.log', 'logs/parts_Y_small.log',
          'logs/relaxed.log', 'logs/identities.log', 'logs/jlines.log', 'logs/yspan.log',
          'logs/bd_check.log', 'logs/small.log', 'logs/sub17_q13.log', 'logs/sub5_q8.log',
          'logs/full.log', 'notes/NOTES.md'):
    logs += '\n\n--- supplement/' + f + ' ---\n' + (sup / f).read_text()
indep = ''
for f in ('records/repro/independent/indep_bd.py', 'records/repro/independent/indep_bd_q3.log',
          'records/repro/independent/indep_bd_q5.log', 'records/repro/independent/indep_bd_q7.log',
          'records/repro/negctl.py', 'records/repro/negctl.log',
          'records/repro/compare_logs.py', 'records/repro/run_suite.sh',
          'records/repro/machine_a_compare.txt', 'records/repro/machine_b_compare.txt',
          'records/repro/yspan_exact_small.log', 'records/repro/yspan_exact_small.py'):
    p = ROOT / f
    if p.exists():
        indep += '\n\n--- ' + f + ' ---\n' + p.read_text()

intro = (
    "You are reviewing a mathematics paper for a strict, careful referee report. Read everything below and then write the report only (no preamble).\n\n"
    "This is a full review of the current revision of the paper: the whole text below is the revision under review. The paper is a mathematics paper with detailed prose proofs, supplementary computer programs, and a Lean 4 core (§9.6: the field model of §4, the lemmas of §§5–6, Theorem 1.4, Theorem 1.2 for C0, and Theorem 1.1 for C0 with Weil's bound as an explicit hypothesis); the supplementary computer programs are a confirmation, not a proof. Judge the text as a referee for a good journal: correctness, rigour, adequacy of the verification record and honesty of the claims.\n\n"
    "THE PAPER (Markdown, house format):\n\n")

what = ("\n\nEXTRA RECORDS:\n\n--- STATEMENT_SHEET.md ---\n" + sheet +
        "\n\n--- GATE.md (signed prior-art gate) ---\n" + gate +
        "\n\n--- SCOUT.md (search log) ---\n" + sco +
        "\n\n--- REPRO.md ---\n" + repro +
        "\n\n--- NUMBERS.md ---\n" + nums +
        "\n\n--- SUPPLEMENT_ERRATA.md ---\n" + errata +
        "\n\n--- LAYER13_BLIND.md ---\n" + l13 +
        "\n\n--- LAYER14.md ---\n" + l14 +
        "\n\n--- LAYER15_CLAIMS.md ---\n" + l15 +
        "\n\n--- REVIEW_TRIAGE.md (all rounds so far) ---\n" + triage +
        "\n\n--- INDEPENDENT SOURCES AND CONTROL LOGS ---\n" + indep +
        "\n\n--- lean/Check.lean (kernel axioms of the 101 main declarations) ---\n" + leancheck +
        "\n\n--- records/lean_statements.txt (statements of the 101 declarations of Check.lean) ---\n" + leanstmts +
        "\n\n--- lean/BD/Bridge.lean (layer 10) ---\n" + leanbridge +
        "\n\n--- records/lean_gate/gate_last.log (tail) ---\n" + leangate +
        leanbatt +
        "\n\n--- THE AUTHOR'S SUPPLEMENT (code, selected logs, NOTES) ---\n" + code + logs + """

YOUR REMIT — check all of it, and report findings:

(A) Mathematics. Is every numbered statement TRUE as stated, with its hypotheses? Check the proofs line by line:
Lemma 3.1 (the congruence q*chi = rho - x mod r: sign, q = -1 mod r), the proof of Theorem 1.2 (a) and (b)
(gcd, semiregular action, the C/C0 consequences), Lemma 3.2 (primitive prime divisor r of q^4-1: r | q^2+1,
ord_r(q)=4, lift of order r, centraliser, conjugacy), the proof of Corollary 1.3 (a)-(c) including the q-lists
(q even: 2,4,16,256; q odd: 3,5,9,11,19,25,29), the model of Section 4 (rays, directions, Q_d, P0/P1, S0/S1,
a_0, eps, e, eq. (3)), Lemma 4.1 and its proof (tangent lines of Q_d, the ray counts, "there are q+1 lines"),
Lemma 4.2 (i)-(iii) and its proof (kappa != 0, gamma^2 = -kappa/kappa^q, at most two points, b in K*),
eq. (4), Lemma 5.1 (i)-(iii) and the four-line count, Lemma 5.2 (the two identities, the affine-line
dependence, "every such line contains a non-square"), Lemma 5.3 (the count over the q-1 lines), Lemma 5.4
(O empty => u^- = 0 via (P4); two o, o' in O contradicting (P5)), the proof of Theorem 1.4 (eq. (5), the
sums of eps_o eta(a_o(z)) over lines, Q_o has q^2+1 points), Lemma 6.1 (the parity c3, the spread lines),
Lemma 6.2 (the |S(z)|^2 expansion, A = 2(q+1)q^2, the T bound via Weil with three roots, S(0)=0,
(A-T)/2 >= (q+1)^2 — check the arithmetic), Lemma 6.3 (character span, the factor 1/2 S(z)), the proof
of Theorem 1.1 (w = w_*, c+c sigma, the two cases, the 4(q+1) classes distinct), Remark 6.4 (16/32, 36/48),
Remark 8.1 (h_{s,t}, the sign), Problems 8.2-8.3, Remark 8.4 (the exchange secants/externals). Look for
edge cases: q = 3, q = 5, q = 9, q = 25, q an odd square, characteristic 3, q = 1 mod 4, the q = 2 case
of Corollary 1.3(b), the statement of Lemma 3.1 versus [Bcoll, Theorem 6.5].

(B) Prose versus code. Compare the paper's description of the computations (Section 7) with the shipped
programs (census.py, pgm.py, parts.py, relaxed.py, identities.py, structure_check.py, jlines.py, yspan.py,
bd_check.py, excl.py, gftab.c, gf.py, gft.py): the model (points as Z/M, lines as translates of q+1 base
lines), the equation per pattern, the roots of unity / residues (modular equality of Gavrilyuk-Metsch
x(x-1)/2 + n(n-x) = 0 mod q+1), the symmetry normalisation k_0 = max, the "quad" redundancy, the parts T/Y
classification, the character sum checks yspan.py (A, the bound, the rank), bd_check.py's (a)-(d), excl.py.
Does the paper claim any property the code does not have, or omit something the code does? Check the
paper's numbers against the shipped logs and against NUMBERS.md. Check that the §7 sentences are all true:
"q <= 31 ... q+2 normalised solutions"; "q <= 19 ... 4(q+1)"; "no modular filter q <= 11"; "parts T q <= 29";
"relaxed q <= 9"; "12579 ... q = 5"; "yspan 30 odd prime powers q <= 101, rank q+1 for q <= 31";
"bd_check q <= 11 ... 2(q+1) times each"; "group C no solution for odd q <= 49" (check the shipped
full.log and the errata!); the proper-subgroup sentences; the middle-parameter sentences.

(C) Verification record. Are the claims of Section 9 supported by REPRO.md, NUMBERS.md, the logs and
records: the 58 hashes, run_check.sh PASS, the two-machine reproduction, the comparison, the independent
re-implementation (what it does and does not cover: q = 3,5,7), the controls, the "what was not re-run"
list, the no-Lean-core argument (§9.6)? Is anything overstated for what the reproduction or the
independent check establishes?

(D) Numbers and the internal statement apparatus. Build two inventories: every printed numbered result
(Theorem 1.1, Theorem 1.2, Corollary 1.3, Theorem 1.4, Lemmas 3.1-3.2, 4.1-4.2, 5.1-5.4, 6.1-6.3,
Remark 6.4, Remark 8.1, Problems 8.2-8.3, Remark 8.4) and every numbered cross-reference and equation
(1)-(5), section and subsection; verify that each reference resolves, that no two statements share a
number, that no stale numbering survives, and that the statement sheet, the verification text and the
paper agree. Check every number in the text against NUMBERS.md.

(E) Prior art and novelty. Are the claims of Section 10 correctly scoped against the signed gate (REFRAME;
EXISTS-FULL rows cited: Theorem 1.2 and Lemma 3.1 from [Bcoll], Remark 8.4 from [GMP18], the preliminaries;
EXISTS-PARTIAL: Corollary 1.3; NONE-FOUND: the rest)? Is the "what is new" sentence exactly the gate's
NONE-FOUND rows? Is the search record honest (counts, dates, coverage limits)? Is Theorem 1.2's attribution
to [Bcoll, Theorems 6.2 and 6.5, Corollary 6.6] accurate?

(F) Consistency and presentation. Abstract against the body (word count 100-350, no citations); references
cited in the text and vice versa; house format rules (British spelling, no machine or host names, no
version token, canonical AI paragraph with the scope sentence); headings and numbering; notational clashes
(e.g. F as field vs form — the form is now Phi).

(G) Limits and interpretation gap. Does the paper say plainly what is proved and what is not claimed
(§11), what the Lean core does and does not formalise and its hypotheses (§9.6), that the computations are finite confirmations only,
what the CP-SAT runs do not certify, and that the author's companion preprints are not peer reviewed?

(H) Any other mathematical, logical or referencing defect, or a statement whose proof has a gap.

OUTPUT FORMAT. Start with one line: "**Verdict: <accept | minor revision | major revision>**" and one
sentence. Then a numbered list of findings, each: "**F<n> (<major|minor|informational>) — <section>.**
<what is wrong> <why it matters> <the concrete fix>". Be specific and terse; quote the offending
phrase. If you find no issue in a category, say so in one line ("Checked: ...; no issue."). Do not
invent problems; do not praise.
""")
rnd = sys.argv[1] if len(sys.argv) > 1 else 'r1'
out = intro + paper + what
(ROOT / 'reviews' / ('prompt_full_' + rnd + '.txt')).write_text(out)
print('prompt', len(out), 'chars; paper sha', hashlib.sha256(paper.encode()).hexdigest()[:16])
