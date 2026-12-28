#!/bin/bash
# run_check.sh -- quick re-run of the checks behind the paper (about a minute; needs gcc and python3 with numpy and ortools).
# Prints QUICK CHECK: PASS at the end if every step gives the recorded result.  None of the checks is part of a proof.
set -u
top="$(cd "$(dirname "$0")" && pwd)"; cd "$top/code"
gcc -O3 -march=native -o gftab gftab.c || { echo "compile failed"; exit 1; }
mkdir -p tab; ok=1
# 1. identities of Sections 4 and 5 and the line types, in the model of PG(3,q)
r=$(for pk in "3 1" "5 1" "7 1"; do python3 identities.py $pk; python3 structure_check.py $pk; done)
n=$(echo "$r" | grep -c "PASS"); if [ "$n" = 6 ] && ! echo "$r" | grep -q FAIL; then echo "1. identities and line types, q = 3, 5, 7: PASS"; else echo "1. identities: FAIL"; echo "$r"; ok=0; fi
# 2. Lemma 4.2 (lines tangent to no quadric) and Lemma 6.1 on every class found by the enumeration
r=$(for pk in "3 1" "5 1" "7 1"; do python3 jlines.py $pk; done); n=$(echo "$r" | grep -c "PASS$")
if [ "$n" = 3 ]; then echo "2. Lemma 4.2 and Lemma 6.1, q = 3, 5, 7: PASS"; else echo "2. Lemma 4.2 / 6.1: FAIL"; echo "$r"; ok=0; fi
# 3. Lemmas 6.2 and 6.3 (character sums, rank of the indicator functions)
r=$(for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1" "17 1" "19 1" "23 1" "5 2"; do python3 yspan.py $pk; done); n=$(echo "$r" | grep -c "PASS$")
if [ "$n" = 10 ]; then echo "3. Lemmas 6.2 and 6.3, q <= 25: PASS"; else echo "3. Lemmas 6.2 / 6.3: FAIL"; echo "$r"; ok=0; fi
# 4. exhaustive enumeration for q = 3, 5, 7 (all solutions, no normalisation): 4(q+1) classes
for t in "3 1 8 16" "5 1 12 24" "7 1 16 32"; do
  set -- $t; r=$(python3 census.py $1 $2 $3 300 | grep "x="); if echo "$r" | grep -q "OPTIMAL, $4 solutions"; then echo "4. enumeration q=$1: $4 classes"; else echo "4. enumeration q=$1: UNEXPECTED: $r"; ok=0; fi
done
# 5. relaxed system (two-tangent lines only, wide ranges, every residue): q+2 normalised solutions
for t in "3 1 5" "5 1 7"; do
  set -- $t; r=$(python3 relaxed.py $1 $2); r=$(echo "$r" | head -1); if echo "$r" | grep -q ": $3 solutions"; then echo "5. relaxed system q=$1: $3 normalised solutions"; else echo "5. relaxed system q=$1: UNEXPECTED: $r"; ok=0; fi
done
# 6. the statements of the paper on the classes found (q = 3, 5)
r=$(for pk in "3 1" "5 1"; do python3 bd_check.py $pk; done); n=$(echo "$r" | grep -c "PASS")
if [ "$n" = 2 ]; then echo "6. formulas of the paper on the classes found, q = 3, 5: PASS"; else echo "6. formulas: FAIL"; echo "$r"; ok=0; fi
# 7. superseded rank condition of Remark 8.1, q <= 61 (not needed for the theorems)
cd "$top/superseded"; gcc -O3 -march=native -o spanning spanning.c || { echo "compile failed"; exit 1; }; out=$(mktemp)
for pk in "3 1" "5 1" "7 1" "3 2" "11 1" "13 1" "17 1" "19 1" "23 1" "5 2" "3 3" "29 1" "31 1" "37 1" "41 1" "43 1" "47 1" "7 2" "53 1" "59 1" "61 1"; do
  set -- $pk; f="$top/code/tab/exp_$1_$((2*$2)).bin"; [ -f "$f" ] || "$top/code/gftab" $1 $((2*$2)) "$f" > /dev/null; ./spanning $1 $2 "$f" >> $out 2>/dev/null
done
if head -21 logs/spanning.log | diff -q - $out > /dev/null; then echo "7. superseded rank condition, q <= 61: same as the log (21 lines)"; else echo "7. superseded rank condition: DIFFERENT from the log"; ok=0; fi
[ $ok = 1 ] && echo "QUICK CHECK: PASS" || echo "QUICK CHECK: FAIL"
