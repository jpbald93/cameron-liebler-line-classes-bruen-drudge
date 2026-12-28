#!/usr/bin/env python3
"""Anchor checks for the PaperBruenDrudge deposit (layers 10-11): references <-> citations,
numbered statements and cross-references, equations, backticked files, Lean declaration names
against the pinned tree lean/, hygiene."""
import re, base64, os, sys

root = os.path.dirname(os.path.abspath(__file__))
paper = open(os.path.join(root, 'PAPER.md'), encoding='utf-8').read()
lines = paper.splitlines()
bad = 0

def err(*a):
    global bad
    bad += 1
    print('FAIL', *a)

# --- references
refs = {}
inref = False
for l in lines:
    if l.strip() == '## References':
        inref = True; continue
    if inref and l.startswith('## '):
        inref = False
    if inref and l.startswith('* '):
        m = re.search(r'\[([A-Za-z0-9]+)\]\s*$', l.strip())
        if m: refs[m.group(1)] = l
if not refs: err('no references parsed')
body = paper.split('## References')[0]
cited = set()
# citation brackets: [KEY] or [KEY; KEY] or [KEY, ...]
for m in re.finditer(r'\[([A-Z][A-Za-z0-9]+(?:\s*[;,]\s*[A-Z][A-Za-z0-9]+)*)(?:\s*,[^\]]*)?\]', body):
    for part in re.split(r'[;,]\s*', m.group(1)):
        tok = part.strip()
        if tok and tok not in ('For',):
            cited.add(tok)
# remove non-citation bracket forms that slipped in (e.g. [o in Y] is lower-case, not matched)
for k in sorted(cited - set(refs)):
    err('citation key without reference entry:', k)
for k in sorted(set(refs) - cited):
    err('reference entry never cited:', k)
print('references:', len(refs), 'cited:', len(cited))

# --- numbered statements inventory
stmts = re.findall(r'\*\*(Theorem|Lemma|Corollary|Remark|Problem) (\d+\.\d+)', body)
print('numbered statements:', [f'{a} {b}' for a, b in stmts])
nums = [b for a, b in stmts]
if len(nums) != len(set(nums)): err('duplicate numbered statement', nums)
printed = set(stmts)
scan0 = re.sub(r'\[[A-Z][^\]]*\]', '', body)          # drop citation brackets
scan0 = scan0.replace('[o in Y]', '').replace('[o notin Y]', '')
scan0 = re.sub(r'\[[^\[\]\n]{0,20}\(t\)[^\[\]\n]{0,40}\]', '', scan0)  # indicator brackets of the proof
refs_found = set(re.findall(r'(Theorem|Lemma|Corollary|Remark|Problem)\s+(\d+\.\d+)', scan0))
for a, b in sorted(refs_found - printed): err('reference to a non-printed statement:', a, b)
for a, b in sorted(printed):
    body2 = re.sub(r'\*\*' + a + r' ' + re.escape(b) + r'\*\*', '', scan0)
    if not re.search(a + r'\s+' + re.escape(b) + r'\b', body2):
        err('printed statement never referenced:', a, b)

# --- equations: every \tag{n} printed, and referenced elsewhere
tags = re.findall(r'\\tag\{(\d+)\}', paper)
print('equation tags:', tags)
for t in tags:
    rest = re.sub(r'\\tag\{' + t + r'\}', '', paper)
    if not re.search(r'\(' + t + r'\)', rest):
        err('equation tag never referenced:', t)

# --- sections and subsections
heads = re.findall(r'^## (\d+)\. ', paper, re.M)
for h in [str(i) for i in range(1, 12)]:
    if h not in heads: err('missing section', h)
subs = set(re.findall(r'^### (\d+\.\d+) ', paper, re.M))
scan = re.sub(r'\[[A-Z][^\]]*\]', '', body)
for m in re.finditer(r'§(\d+(?:\.\d+)?)', scan):
    sec = m.group(1)
    if '.' not in sec:
        if sec not in heads: err('section reference unresolved: §' + sec)
    else:
        if sec not in subs: err('subsection reference unresolved (no heading): §' + sec)

# --- backticked file names exist somewhere in the deposit / tree
names = set()
for dp, dn, fs in os.walk(root):
    for f in fs: names.add(f)
for m in re.finditer(r'`([^`]+)`', body):
    tok = m.group(1)
    if not re.search(r'\.(md|py|c|zip|txt|log|json|sh|pdf|tex)\b', tok): continue
    if '*' in tok or tok.startswith('./'): continue
    base = os.path.basename(tok.split()[0])
    if base not in names: err('backticked file not in deposit:', tok)


# --- Lean declaration names named in section 9.6 exist in the pinned tree lean/
import glob
lean_decls = set()
for f in glob.glob(os.path.join(root, 'lean', 'BD', '*.lean')) + [os.path.join(root, 'lean', 'BD.lean'), os.path.join(root, 'lean', 'Check.lean')]:
    if not os.path.exists(f): continue
    for line in open(f, encoding='utf-8'):
        m = re.match(r"\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|private\s+|protected\s+)?(?:theorem|lemma|def|abbrev|instance|structure|inductive)\s+([A-Za-z_][\w\'₀-₉]*)", line)
        if m: lean_decls.add(m.group(1))
if not lean_decls: err('no Lean declarations parsed from lean/')
sec = paper[paper.index('### 9.6'):paper.index('## 10.')]
allow = {'BD','Check.lean','PAPER','propext','Classical.choice','Quot.sound','IsCLClass','Weil3',
         'WeilBoundSplit L','WeilBoundSplit','Mathlib','bruenDrudge','BD/Bridge.lean','sorry',
         'propext, Classical.choice, Quot.sound','S(z)≠0','Q_d','Y(s,t)','lean/','v4.25.0','False','True','MulChar','Lset','weil_drops_hyp'}
for m in re.finditer(r'`([^`\n]+)`', sec):
    tok = m.group(1)
    if tok in allow: continue
    if re.fullmatch(r'[0-9a-f]{40}', tok): continue
    if re.fullmatch(r"[A-Za-z_][\w\'₀-₉]*", tok) and tok not in lean_decls:
        err('Lean declaration not in the pinned tree:', tok)

# --- hygiene
for badw in tuple(base64.b64decode(x).decode() for x in (b'Z21rdGVj', b'Sm9zaHMtTWFj', b'amFja2FnZW50', b'MTAwLjcyLjEzMi41NQ==', b'MTAwLjEwMS4xNjAuNjY=', b'amFja2FnZW50')) + ('TODO', 'TBD', 'FIXME', '0000000'):
    if badw in paper: err('forbidden token in paper:', badw)
for m in re.finditer(r'\bv\d+(?:\.\d+)*\b', body):
    if not re.fullmatch(r'v4(?:\.\d+)*', m.group(0)): err('version token:', m.group(0))

print('namecheck:', 'OK' if bad == 0 else f'{bad} problems')
sys.exit(1 if bad else 0)
