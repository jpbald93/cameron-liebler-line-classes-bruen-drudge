#!/bin/bash
# gate.sh — repo-level gate for PaperBruenDrudge (Bruen–Drudge CL classes, cyclic group of order (q^2+1)/2).
# On success prints exactly one line:   PASS (<n> declarations, standard axioms only)
set -u
export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")" || { echo "FAIL: cannot cd to repo"; exit 1; }
mkdir -p checks/evidence
LOG=checks/evidence/gate_last.log
: > "$LOG"
log()  { printf '%s\n' "$*" >> "$LOG"; }
fail() { log "FAIL: $*"; echo "FAIL: $*"; exit 1; }
log "gate.sh $(date -u '+%Y-%m-%d %H:%M:%S UTC') in $(pwd)"

REQUIRED="BD.sum_eta_affine BD.sum_eta_mul_affine BD.sum_eta_sq_sub BD.sum_eta_binary BD.sum_eta_quadratic BD.card_binary_zeros BD.card_ptsOn_line BD.line_types BD.refl_isometry BD.exists_isometry_singular BD.exists_isometry_of_eq BD.polar_ne_zero_of_noLine BD.isometry_orbits BD.tangentCount_const BD.isCLClass_compl BD.bd_isCLClass BD.bd_compl_isCLClass BD.bdSet_map_iff BD.radon_identity BD.radon_inversion BD.weights_unique BD.clWeight_invariant BD.weight_formula BD.lines_in_plane BD.penttila BD.residue_congr BD.FieldModel.phiA_noLine BD.FieldModel.card_quadric BD.FieldModel.sum_eta_phiA BD.FieldModel.bdWeight_total BD.FieldModel.bd_classes_C0 BD.FieldModel.C0_orbit_iff BD.FieldModel.C_orbit_iff BD.FieldModel.weight_const_on_rays BD.FieldModel.equation4 BD.FieldModel.equation4_symm BD.FieldModel.x_int BD.FieldModel.kdiff BD.FieldModel.lemma51_i BD.FieldModel.card_nonzero_squares BD.FieldModel.card_ray BD.FieldModel.axis_unique BD.FieldModel.axis_exists BD.FieldModel.x_eq_half_mul BD.FieldModel.theorem12_C0 BD.FieldModel.no_line_of_x_zero BD.FieldModel.theorem12_C0_half BD.FieldModel.sum_Cray BD.FieldModel.two_sum_Cray BD.FieldModel.four_lines BD.FieldModel.lemma51_ii BD.FieldModel.lemma51_iii BD.FieldModel.lemma52 BD.FieldModel.lemma52_second BD.FieldModel.affine_sum_depends BD.FieldModel.card_nonsquares_L BD.FieldModel.affine_line_square_nonsquare BD.FieldModel.lemma53 BD.FieldModel.lemma53_P1 BD.FieldModel.chi_sum_one BD.FieldModel.affine_sum_of_O_empty BD.FieldModel.O_nonempty BD.FieldModel.card_eta_prod BD.FieldModel.O_P0_le_one BD.FieldModel.O_P1_le_one BD.FieldModel.exists_form_vanishing BD.FieldModel.affine_sum_notO BD.FieldModel.equation5 BD.FieldModel.equation5_P1 BD.FieldModel.theorem14a BD.FieldModel.theorem14a_points BD.FieldModel.theorem14a_unique BD.FieldModel.lineSum_of_points BD.FieldModel.tangents_of_lineSum BD.FieldModel.mem_image_sigma_iff BD.FieldModel.theorem14 BD.gcd_sq_add_one_odd BD.gcd_sq_add_one_even BD.eq_half_of_dvd BD.FieldModel.bd_satisfies_theorem11 BD.FieldModel.nu_lineVec BD.FieldModel.nu_tauE BD.FieldModel.tauE_map_lineW BD.FieldModel.etaSum_zero_of_tau BD.FieldModel.card_singOn_of_tau BD.FieldModel.line_parity BD.FieldModel.lemma61 BD.FieldModel.ortho_alpha BD.FieldModel.fixed_mem_F BD.FieldModel.sum_mulChar_ratio BD.FieldModel.inner_eq BD.FieldModel.inner_ne_re BD.FieldModel.card_eq_pairs BD.FieldModel.lemma62 BD.FieldModel.sum_mulChar_eq_zero BD.FieldModel.inversion BD.FieldModel.lemma63 BD.FieldModel.weil3_of_weilBoundSplit BD.FieldModel.theorem11_only_if BD.FieldModel.theorem11C0_of_weil BD.NonVacuity.bd_PG33 BD.bridge_isCLClass_iff BD.bridge_line_iff BD.bridge_isIsometry_iff BD.bridge_isSqSimilitude_iff BD.bridge_mem_ptsOn_iff BD.bridge_mem_singOn_iff BD.bridge_bdSet_eq BD.bridge_bdComplSet_eq BD.bridge_bdWeight_eq BD.FieldModel.bridge_nu_eq BD.FieldModel.bridge_phiA_eq BD.FieldModel.bridge_mulK_eq BD.FieldModel.bridge_C0Invariant_iff BD.FieldModel.bridge_theorem11C0_of_weil BD.FieldModel.bridge_theorem11_only_if BD.FieldModel.bridge_theorem12_C0 BD.FieldModel.bridge_theorem12_C0_half BD.FieldModel.bridge_theorem14 BD.FieldModel.bridge_theorem14a BD.FieldModel.bridge_theorem14a_unique BD.FieldModel.bridge_theorem14a_points BD.FieldModel.bridge_lemma51_i BD.FieldModel.bridge_lemma51_ii BD.FieldModel.bridge_lemma51_iii BD.FieldModel.bridge_lemma52 BD.FieldModel.bridge_lemma52_second BD.FieldModel.bridge_lemma53 BD.FieldModel.bridge_lemma53_P1 BD.FieldModel.bridge_O_nonempty BD.FieldModel.bridge_O_P0_le_one BD.FieldModel.bridge_O_P1_le_one BD.FieldModel.bridge_lemma61 BD.FieldModel.bridge_lemma62 BD.FieldModel.bridge_lemma63 BD.FieldModel.bridge_equation4 BD.FieldModel.bridge_equation4_symm BD.FieldModel.bridge_equation5 BD.FieldModel.bridge_equation5_P1 BD.FieldModel.bridge_bd_satisfies_theorem11 BD.FieldModel.bridge_bd_classes_C0 BD.FieldModel.bridge_phiA_noLine BD.FieldModel.bridge_card_quadric BD.bridge_bd_isCLClass BD.bridge_bd_compl_isCLClass BD.bridge_radon_inversion BD.bridge_isometry_orbits BD.bridge_weights_unique BD.bridge_weight_formula BD.bridge_penttila"

[ -f lake-manifest.json ] || fail "lake-manifest.json missing"
ls BD/*.lean >/dev/null 2>&1 || fail "no BD/*.lean sources"
MODULES="BD $(for f in BD/*.lean; do b=$(basename "$f" .lean); echo "BD.$b"; done | tr '\n' ' ')"
SOURCES="BD.lean $(ls BD/*.lean | tr '\n' ' ')"
log "sources: $SOURCES"

# --- stage 0: forbidden tokens ---------------------------------------------------------------
FORBID='native_decide|\baxiom\b|#eval|#exit|\brun_cmd\b|\brun_tac\b|\binitialize\b|\bIO\b|\bdebug\.|\bmacro\b|\bmacro_rules\b|\belab\b|\belab_rules\b|\bsyntax\b|import Lean|open Lean|implemented_by|@\[extern|\bunsafe\b|@\[csimp|ofReduceBool|\bsimproc\b'
hits=$(grep -nE "$FORBID" $SOURCES)
if [ -n "$hits" ]; then
  log "$hits"
  first=$(printf '%s\n' "$hits" | head -1 | cut -c1-160)
  fail "forbidden token: $first"
fi
hits2=$(grep -nE '(^|;)[[:space:]]*(sorry|admit)[[:space:]]*$' $SOURCES)
if [ -n "$hits2" ]; then
  log "$hits2"; fail "standalone sorry/admit: $(printf '%s' "$hits2" | head -1 | cut -c1-160)"
fi
log "stage 0: no forbidden tokens"

# --- stage 1: build --------------------------------------------------------------------------
build=$(lake build BD $MODULES 2>&1); bst=$?
log "--- lake build (exit $bst)"; log "$(printf '%s\n' "$build" | tail -40)"
[ "$bst" -eq 0 ] || { e=$(printf '%s\n' "$build" | grep -m1 -E 'error' | cut -c1-200); fail "build: ${e:-lake build exited $bst}"; }
printf '%s\n' "$build" | grep -qE '(^|[^a-zA-Z])error(:|\()' && fail "build: error in build output"
printf '%s\n' "$build" | grep -qE "declaration uses ['\`]sorry['\`]" && fail "build: declaration uses 'sorry'"

# --- stage 2: axiom report on REQUIRED -------------------------------------------------------
GATE=checks/AxiomsGate.lean
{
  echo "-- generated by gate.sh; do not edit"
  echo "import BD"
  for m in $MODULES; do echo "import $m"; done
  for t in $REQUIRED; do echo "#print axioms $t"; done
} > "$GATE"
out=$(lake env lean "$GATE" 2>&1); ost=$?
log "--- lake env lean $GATE (exit $ost)"; log "$out"
miss=$(printf '%s\n' "$out" | grep -oE "Unknown (constant|identifier) \`[^\`]+\`" | sed -E 's/.*`(.*)`/\1/' | tr '\n' ' ')
[ -n "$miss" ] && fail "missing REQUIRED declaration(s): $miss"
[ "$ost" -eq 0 ] || fail "axiom report: lean exited $ost"
printf '%s\n' "$out" | grep -qE '(^|:)[[:space:]]*error' && fail "axiom report: Lean reported an error"
flat=$(printf '%s\n' "$out" | awk '/^'"'"'/{if(buf!="")print buf; buf=$0; next} {buf=buf" "$0} END{if(buf!="")print buf}')
reports=$(printf '%s\n' "$flat" | grep -E "depends on axioms|does not depend on any axioms")
n=0
for t in $REQUIRED; do
  te=$(printf '%s' "$t" | sed 's/[.]/\\./g')
  c=$(printf '%s\n' "$reports" | grep -cE "^'$te' (depends on axioms|does not depend)")
  [ "$c" -eq 1 ] || fail "expected one axiom report for BD.$t, found $c"
  n=$((n+1))
done
nr=$(printf '%s\n' "$reports" | grep -c .)
[ "$nr" -eq "$n" ] || fail "unexpected extra axiom reports ($nr reports for $n declarations)"
ALLOW='^(propext|Classical\.choice|Quot\.sound)$'
bad=$(printf '%s\n' "$reports" | grep "depends on axioms" | sed 's/.*depends on axioms: *\[//; s/\].*//' \
      | tr ',' '\n' | sed 's/^ *//; s/ *$//' | grep -v '^$' | sort -u | grep -vE "$ALLOW" | tr '\n' ' ')
[ -n "$bad" ] && fail "nonstandard axioms: $bad"
printf '%s\n' "$reports" | grep -q 'sorryAx' && fail "axiom report mentions sorryAx"
log "stage 2: $n REQUIRED declarations, standard axioms only"

# --- stage 3: sweep of every constant defined in a BD module ------------------------------
SWEEP=checks/AxiomsSweep.lean
{
  echo "-- generated by gate.sh; do not edit"
  echo "import BD"
  for m in $MODULES; do echo "import $m"; done
  cat <<'LEAN'
open Lean Elab Command in
elab "#bd_sweep" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut n : Nat := 0
  let mut bad : Array String := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? c then
      if (`BD).isPrefixOf mods[idx.toNat]! then
        n := n + 1
        for a in (← liftCoreM <| Lean.collectAxioms c) do
          unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
            bad := bad.push s!"{c} -> {a}"
  logInfo m!"SWEEP {n} constants, {bad.size} nonstandard"
  for b in bad do logInfo m!"SWEEPBAD {b}"
#bd_sweep
LEAN
} > "$SWEEP"
sw=$(lake env lean "$SWEEP" 2>&1); sst=$?
log "--- lake env lean $SWEEP (exit $sst)"; log "$sw"
[ "$sst" -eq 0 ] || fail "sweep: lean exited $sst"
sline=$(printf '%s\n' "$sw" | grep -oE 'SWEEP [0-9]+ constants, [0-9]+ nonstandard' | head -1)
[ -n "$sline" ] || fail "sweep: no SWEEP line"
nconst=$(printf '%s' "$sline" | awk '{print $2}'); nbad=$(printf '%s' "$sline" | awk '{print $4}')
[ "$nconst" -gt 0 ] || fail "sweep: no BD constants found"
if [ "$nbad" -ne 0 ]; then
  b=$(printf '%s\n' "$sw" | grep -oE 'SWEEPBAD .*' | head -3 | sed 's/SWEEPBAD //' | tr '\n' ';')
  fail "nonstandard axioms (sweep, $nbad constants): $b"
fi
log "stage 3: sweep of $nconst BD constants, standard axioms only"

log "PASS ($n declarations, standard axioms only)"
echo "PASS ($n declarations, standard axioms only)"
