#!/bin/bash
# run_suite.sh <unpack_top> <out_dir> [heavy=0|1]
# Reproduces every computation claimed in Section 7 of the paper from a fresh unpack
# of cl-singer-bruen-drudge.zip.  Each stage runs from the unpack; per-q logs are
# written separately and then concatenated in q order.
# NOTE: q = p^k is always passed as the prime p and the exponent k:
#   9 = "3 2", 25 = "5 2", 27 = "3 3", 49 = "7 2", 81 = "3 4".
set -u
TOP="$1"; OUT="$2"; HEAVY="${3:-0}"
mkdir -p "$OUT"; TOP="$(cd "$TOP" && pwd)"; OUT="$(cd "$OUT" && pwd)"; cd "$TOP/code" || exit 1
gcc -O3 -march=native -o gftab gftab.c > "$OUT/00_gcc.log" 2>&1 || gcc -O3 -o gftab gftab.c >> "$OUT/00_gcc.log" 2>&1
( cd "$TOP" && sha256sum -c SHA256SUMS ) > "$OUT/00_sha256.log" 2>&1
echo "sha $(grep -c ': OK' "$OUT/00_sha256.log") ok $(grep -c 'FAILED' "$OUT/00_sha256.log") failed" > "$OUT/00_sha256_summary.txt"
# pre-build all field tables sequentially (avoids concurrent gftab writers)
python3 - <<'PY' > "$OUT/00_tab_prebuild.log" 2>&1
from gft import GFT
qs = [(2,3),(3,1),(5,1),(7,1),(3,2),(11,1),(13,1),(17,1),(19,1),(23,1),(5,2),(3,3),(29,1),(31,1),
      (37,1),(41,1),(43,1),(47,1),(7,2),(53,1),(59,1),(61,1),(67,1),(71,1),(73,1),(79,1),(3,4),
      (83,1),(89,1),(97,1),(101,1)]
seen = set()
for p,k in qs:
    for n in (2*k, 4*k):
        if (p,n) not in seen:
            seen.add((p,n)); GFT(p,n)
print('tables', len(seen))
PY

# ---- stage 1: identities and structure (q <= 13) ----
( for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1"; do set -- $pk; python3 identities.py $1 $2; python3 structure_check.py $1 $2; done ) > "$OUT/01_identities.log" 2>&1 &
# ---- stage 2: jlines (q <= 17) ----
( for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1" "17 1"; do set -- $pk; python3 jlines.py $1 $2; done ) > "$OUT/02_jlines.log" 2>&1 &
# ---- stage 3: yspan, 30 odd prime powers q <= 101 ----
( for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1" "17 1" "19 1" "23 1" "5 2" "3 3" "29 1" "31 1" "37 1" "41 1" "43 1" "47 1" "7 2" "53 1" "59 1" "61 1" "67 1" "71 1" "73 1" "79 1" "3 4" "83 1" "89 1" "97 1" "101 1"; do set -- $pk; python3 yspan.py $1 $2; done ) > "$OUT/03_yspan.log" 2>&1 &
# ---- stage 4: census with symmetry (q <= 31), one log per q ----
for pk in "3 1 8" "5 1 12" "7 1 16" "3 2 20" "11 1 24" "13 1 28" "17 1 36" "19 1 40" "23 1 48" "5 2 52" "3 3 56" "29 1 60" "31 1 64"; do
  set -- $pk
  ( python3 census.py $1 $2 $3 7000 symm > "$OUT/04_symm_q$(( $1 ** $2 )).log" 2>&1 ) &
done
# ---- stage 5: census full, no normalisation (q <= 19) ----
for pk in "3 1 8" "5 1 12" "7 1 16" "3 2 20" "11 1 24" "13 1 28" "17 1 36" "19 1 40"; do
  set -- $pk
  ( python3 census.py $1 $2 $3 2000 > "$OUT/05_full_q$(( $1 ** $2 )).log" 2>&1 ) &
done
# ---- stage 6: census without modular filter (q <= 11) ----
for pk in "3 1 8" "5 1 12" "7 1 16" "3 2 20" "11 1 24"; do
  set -- $pk
  ( python3 census.py $1 $2 $3 600 nomod > "$OUT/06_nomod_q$(( $1 ** $2 )).log" 2>&1 ) &
done
# ---- stage 7: parts T (q <= 29) and Y (q = 3, 5) ----
for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1" "17 1" "19 1" "23 1" "5 2" "3 3" "29 1"; do
  set -- $pk
  ( python3 parts.py $1 $2 T 2000 > "$OUT/07_partsT_q$(( $1 ** $2 )).log" 2>&1 ) &
done
for pk in "3 1" "5 1"; do
  set -- $pk
  ( python3 parts.py $1 $2 Y 600 > "$OUT/07_partsY_q$(( $1 ** $2 )).log" 2>&1 ) &
done
# ---- stage 8: relaxed system (q <= 9) ----
( for pk in "3 1" "5 1" "7 1" "3 2"; do set -- $pk; python3 relaxed.py $1 $2; done ) > "$OUT/08_relaxed.log" 2>&1 &
# ---- stage 9: bd_check (q <= 11) ----
( for pk in "3 1" "5 1" "7 1" "3 2" "11 1"; do set -- $pk; python3 bd_check.py $1 $2; done ) > "$OUT/09_bd_check.log" 2>&1 &
# ---- stage 10: group C (N = q+1), odd prime powers q <= 49 (includes q=3,7,9 absent from the shipped log) ----
for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1" "17 1" "19 1" "23 1" "5 2" "3 3" "29 1" "31 1" "37 1" "41 1" "43 1" "47 1" "7 2"; do
  set -- $pk
  q=$(( $1 ** $2 ))
  ( python3 census.py $1 $2 $(( $q + 1 )) 300 > "$OUT/10_fullC_q$q.log" 2>&1 ) &
done
# ---- stage 11: small proper subgroups ----
( python3 census.py 7 1 80 300 symm > "$OUT/11_small_q7_ord5.log" 2>&1 ) &
( python3 census.py 2 3 45 300 symm > "$OUT/11_small_q8_ord13.log" 2>&1 ) &
# the shipped log is cut off during x=85; the four claimed lines are reproduced by xonly runs
# (the machine runs used the loop, stopped after x=68, and gave the same four lines)
( for xo in 17 34 51 68; do python3 census.py 13 1 140 2000 symm xonly=$xo; done > "$OUT/11_sub17_q13.log" 2>&1 ) &
# order 5 in q=8: x = 10 settled, x = 20 and x = 25 not settled (per-residue limits used in the
# reproduction: 200 s, 450 s, 300 s; the shipped runs used 150 s per residue)
( python3 census.py 2 3 117 200 symm xonly=10 > "$OUT/11_sub5_q8_x10.log" 2>&1 ) &
( python3 census.py 2 3 117 450 symm xonly=20 > "$OUT/11_sub5_q8_x20.log" 2>&1 ) &
( python3 census.py 2 3 117 300 symm xonly=25 > "$OUT/11_sub5_q8_x25.log" 2>&1 ) &
# excluded-only x = 5, 15, 30 (instant, modular equality)
( for xo in 5 15 30; do python3 census.py 2 3 117 60 symm xonly=$xo; done > "$OUT/11_sub5_q8_excl.log" 2>&1 ) &
# ---- stage 12: superseded rank condition (not needed for the theorems) ----
( cd "$TOP/superseded" && gcc -O3 -march=native -o spanning spanning.c > "$OUT/12_spanning_gcc.log" 2>&1 || gcc -O3 -o spanning spanning.c >> "$OUT/12_spanning_gcc.log" 2>&1; out=$(mktemp)
  for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1" "17 1" "19 1" "23 1" "5 2" "3 3" "29 1" "31 1" "37 1" "41 1" "43 1" "47 1" "7 2" "53 1" "59 1" "61 1"; do
    set -- $pk; f="$TOP/code/tab/exp_$1_$((2*$2)).bin"
    [ -f "$f" ] || "$TOP/code/gftab" $1 $((2*$2)) "$f" > /dev/null
    ./spanning $1 $2 "$f" >> $out 2>/dev/null
  done
  head -21 logs/spanning.log | diff -q - $out > /dev/null && echo "SPANNING_MATCH=1" || echo "SPANNING_MATCH=0" ) > "$OUT/12_spanning.log" 2>&1 &

# ---- stage 13 (heavy, optional): the 3000 s time-limited 'not settled' runs ----
if [ "$HEAVY" = "1" ]; then
  ( python3 census.py 13 1 140 3000 symm xonly=85 rho=0 > "$OUT/13_sub17_q13_x85_rho0.log" 2>&1 ) &
  ( python3 excl.py 13 1 140 85 8 3000 1 > "$OUT/13_sub17_q13_x85_rho8_excl.log" 2>&1 ) &
  ( python3 excl.py 7 1 80 25 5 3000 1 > "$OUT/13_sub5_q7_x25_rho5_excl.log" 2>&1 ) &
  ( python3 census.py 2 3 117 1500 symm xonly=25 > "$OUT/13_sub5_q8_x25_3000.log" 2>&1 ) &   # 2 residues x 1500 s = 3000 s
fi
wait

# concatenate per-q census / parts logs in the shipped order
cat "$OUT"/04_symm_q3.log "$OUT"/04_symm_q5.log "$OUT"/04_symm_q7.log "$OUT"/04_symm_q9.log \
    "$OUT"/04_symm_q11.log "$OUT"/04_symm_q13.log "$OUT"/04_symm_q17.log "$OUT"/04_symm_q19.log \
    "$OUT"/04_symm_q23.log "$OUT"/04_symm_q25.log "$OUT"/04_symm_q27.log "$OUT"/04_symm_q29.log \
    "$OUT"/04_symm_q31.log > "$OUT/04_census_symm.log" 2>/dev/null
cat "$OUT"/05_full_q3.log "$OUT"/05_full_q5.log "$OUT"/05_full_q7.log "$OUT"/05_full_q9.log \
    "$OUT"/05_full_q11.log "$OUT"/05_full_q13.log "$OUT"/05_full_q17.log "$OUT"/05_full_q19.log \
    > "$OUT/05_census_full.log" 2>/dev/null
cat "$OUT"/06_nomod_q3.log "$OUT"/06_nomod_q5.log "$OUT"/06_nomod_q7.log "$OUT"/06_nomod_q9.log \
    "$OUT"/06_nomod_q11.log > "$OUT/06_census_nomod.log" 2>/dev/null
cat "$OUT"/07_partsT_q3.log "$OUT"/07_partsT_q5.log "$OUT"/07_partsT_q7.log "$OUT"/07_partsT_q9.log \
    "$OUT"/07_partsT_q11.log "$OUT"/07_partsT_q13.log "$OUT"/07_partsT_q17.log "$OUT"/07_partsT_q19.log \
    "$OUT"/07_partsT_q23.log "$OUT"/07_partsT_q25.log "$OUT"/07_partsT_q27.log "$OUT"/07_partsT_q29.log \
    > "$OUT/07_partsT.log" 2>/dev/null
cat "$OUT"/07_partsY_q3.log "$OUT"/07_partsY_q5.log > "$OUT/07_partsY.log" 2>/dev/null
cat "$OUT"/10_fullC_q3.log "$OUT"/10_fullC_q5.log "$OUT"/10_fullC_q7.log "$OUT"/10_fullC_q9.log \
    "$OUT"/10_fullC_q11.log "$OUT"/10_fullC_q13.log "$OUT"/10_fullC_q17.log "$OUT"/10_fullC_q19.log \
    "$OUT"/10_fullC_q23.log "$OUT"/10_fullC_q25.log "$OUT"/10_fullC_q27.log "$OUT"/10_fullC_q29.log \
    "$OUT"/10_fullC_q31.log "$OUT"/10_fullC_q37.log "$OUT"/10_fullC_q41.log "$OUT"/10_fullC_q43.log \
    "$OUT"/10_fullC_q47.log "$OUT"/10_fullC_q49.log > "$OUT/10_fullC.log" 2>/dev/null
cat "$OUT"/11_small_q7_ord5.log "$OUT"/11_small_q8_ord13.log > "$OUT/11_small.log" 2>/dev/null
cat "$OUT"/11_sub5_q8_x10.log "$OUT"/11_sub5_q8_x20.log "$OUT"/11_sub5_q8_x25.log > "$OUT/11_sub5_q8.log" 2>/dev/null
# completion marker only when no log carries an error token
if grep -lE "Traceback|Error|UNEXPECTED|MODEL_INVALID" "$OUT"/*.log > /dev/null 2>&1; then
  echo "SUITE_FAILED: error token in a log" > "$OUT/SUITE_FAILED"
else
  echo DONE > "$OUT/SUITE_DONE"
fi
