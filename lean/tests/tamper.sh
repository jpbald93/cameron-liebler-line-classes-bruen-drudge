#!/bin/bash
# tests/tamper.sh — eight planted statement defects for PaperBruenDrudge (BD).
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.." || exit 1
mkdir -p checks/evidence
LOG=checks/evidence/tamper_last.log
: > "$LOG"
log()  { printf '%s\n' "$*" >> "$LOG"; }
FAILED=0
mutate() {
  local f="$1" old="$2" new="$3"
  cp "$f" "$f.bak"
  python3 - "$f" "$old" "$new" <<'PY'
import sys
f, old, new = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(f).read()
assert s.count(old) >= 1, "pattern not found: " + old[:60]
t = s.replace(old, new, 1)
assert t != s
open(f, "w").write(t)
PY
  if [ $? -ne 0 ]; then log "MUTATION-FAILED-TO-APPLY $f"; FAILED=1; cp "$f.bak" "$f"; rm -f "$f.bak"; return 1; fi
}
check() {
  local name="$1" f="$2" old="$3" new="$4"
  mutate "$f" "$old" "$new" || return
  out=$(lake env lean "$f" 2>&1); rc=$?
  if [ "$rc" -eq 0 ]; then
    log "NOT OK $name survived"; log "$(printf '%s\n' "$out" | tail -15)"
    echo "NOT OK $name survived"; FAILED=1
  else
    log "ok $name rejected (exit $rc)"; log "$(printf '%s\n' "$out" | tail -6)"
    echo "ok $name rejected"
  fi
  cp "$f.bak" "$f"; rm -f "$f.bak"
}
check sum_eta_affine_zero BD/CharSums.lean '    ∑ μ : F, η (α + μ * β) = 0 := by' '    ∑ μ : F, η (α + μ * β) = 1 := by'
check card_quadric_value BD/Count.lean '      = Fintype.card F ^ 2 + 1 := by' '      = Fintype.card F ^ 2 + 2 := by'
check isometry_orbits_sign BD/Orthogonal.lean '        (Φ P.rep ≠ 0 ∧ Φ R.rep ≠ 0 ∧ η (Φ P.rep) = η (Φ R.rep))) := by' '        (Φ P.rep ≠ 0 ∧ Φ R.rep ≠ 0 ∧ η (Φ P.rep) ≠ η (Φ R.rep))) := by'
check gcd_odd_value BD/Theorem11.lean 'theorem gcd_sq_add_one_odd (q : ℕ) (hq : Odd q) : Nat.gcd (q ^ 2 + 1) (q + 1) = 2 := by' 'theorem gcd_sq_add_one_odd (q : ℕ) (hq : Odd q) : Nat.gcd (q ^ 2 + 1) (q + 1) = 1 := by'
check theorem12_half_value BD/Rays.lean '    (hout : ∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ Lset) :
    ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 1) / 2 := by' '    (hout : ∃ W : Submodule F (L × L), Module.finrank F W = 2 ∧ W ∉ Lset) :
    ∑ P : ℙ F (L × L), c P = ((Fintype.card F : ℚ) ^ 2 + 2) / 2 := by'
check bd_isCLClass_compl_sign BD/BruenDrudge.lean '    IsCLClass (bdSet Φ ε) :=' '    IsCLClass (bdSet Φ (-ε)) :='
check lemma51_ii_count BD/FourLines.lean '    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, a0 * l'"'"')]) ∈ Lset then 1 else 0)
      = (2 : ℕ) := by' '    + (if Submodule.span F (Set.range ![((a0 * l, 0) : L × L), (0, a0 * l'"'"')]) ∈ Lset then 1 else 0)
      = (3 : ℕ) := by'
check weil_drops_hyp BD/Theorem11Proof.lean 'theorem theorem11C0_of_weil (hF : ringChar F ≠ 2) (hL : Fintype.card L = Fintype.card F ^ 2)' 'theorem theorem11C0_of_weil (hL : Fintype.card L = Fintype.card F ^ 2)'
if [ "$FAILED" -eq 0 ]; then
  echo "ALL 8 TAMPERING TESTS REJECTED"
else
  echo "TAMPERING TESTS FAILED"; exit 1
fi
