#!/bin/bash
# run_spanning_first.sh lo hi logfile -- for all odd prime powers q in [lo,hi]: find one spanning pair (0,A') (this proves S(q))
lo=$1; hi=$2; log=$3; lst=$(mktemp)
python3 - "$lo" "$hi" <<'PY' > $lst
import sys
lo, hi = int(sys.argv[1]), int(sys.argv[2])
for q in range(max(lo, 3) | 1, hi + 1, 2):
    for p in range(3, q + 1, 2):
        if q % p == 0:
            k, m = 0, q
            while m % p == 0: m //= p; k += 1
            if m == 1: print(p, k)
            break
PY
while read p k; do
  f=tab/exp_${p}_$((2*k)).bin; [ -f "$f" ] || ./gftab $p $((2*k)) $f > /dev/null
  ./spanning $p $k $f 2147483629 first >> "$log" 2>/dev/null
done < $lst
echo "DONE $lo..$hi" >> "$log"
