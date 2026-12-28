#!/bin/bash
# run_spanning.sh lo hi logfile -- the Spanning Lemma for all odd prime powers q with lo <= q <= hi
lo=$1; hi=$2; log=$3; lst=$(mktemp)
python3 - "$lo" "$hi" <<'PY' > $lst
import sys
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for q in range(max(lo, 3), hi + 1, 2):
    for p in range(3, q + 1, 2):
        if all(p % d for d in range(3, int(p ** 0.5) + 1, 2)) and q % p == 0:
            k, m = 0, q
            while m % p == 0: m //= p; k += 1
            if m == 1: print(p, k)
            break
PY
while read p k; do
  f=tab/exp_${p}_$((2*k)).bin; [ -f "$f" ] || ./gftab $p $((2*k)) $f > /dev/null
  ./spanning $p $k $f >> "$log"
done < $lst
echo "DONE $lo..$hi" >> "$log"
