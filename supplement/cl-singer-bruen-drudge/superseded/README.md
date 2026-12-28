# Superseded: the rank condition of Draft v1

Draft v1 (`singer_v1.pdf`) proved the main theorem under a rank condition S(q), checked by computer for the odd prime
powers q < 2000.  Draft v2 does not use it (see Remark 8.1 of the paper).  The programs and logs are kept for the record.

To run them, inside this folder:

    gcc -O3 -march=native -o gftab gftab.c && gcc -O3 -march=native -o spanning spanning.c && mkdir -p tab
    ./run_spanning_first.sh 3 100 mylog.txt      # one spanning pair for every odd prime power in the range
    ./run_spanning.sh 3 61 mylog2.txt            # all pairs (0,A')

`logs/spanning_first_pair.log`, `logs/spanning_first_pair_2000.log`: one spanning pair for every odd prime power q < 2000.
`logs/spanning.log` (+ `spanning_details.log`, `spanning_second_prime.log`): all pairs for q <= 349; for q = 169 and 289 four
pairs through each direction have rank q-1 modulo the primes tried.
