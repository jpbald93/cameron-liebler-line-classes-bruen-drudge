/* spanning p k expfile [prime [first]] -- the Spanning Lemma for q = p^k odd (exact, by ranks modulo the prime 2147483629).
   L = F_{q^2} with generator g (table expfile from gftab p 2k).  Directions: g^i, i = 0..q; P0 = even i, P1 = odd i.
   sgn(i,j) = eta( (g^i g^{jq} - g^{iq} g^j)/delta ), delta = g^{(q+1)/2};  h_{A,B}(v) = sgn(A,v) sgn(v,B).
   For every even A' != 0: rank of the q+1 functions h_{0,B}, h_{A',B} (B odd) is q for a 'spanning' pair.  Prints the numbers of spanning and non-spanning pairs (0,A'). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint64_t P = 2147483629ULL;          /* a prime below 2^31; another one can be given as 4th argument */
static uint64_t pw(uint64_t a, uint64_t e) { uint64_t r = 1; a %= P; while (e) { if (e & 1) r = r * a % P; a = a * a % P; e >>= 1; } return r; }
int main(int argc, char **argv) {
    int p = atoi(argv[1]), k = atoi(argv[2]); if (argc > 4) P = strtoull(argv[4], 0, 10); int first = argc > 5;        /* 5th argument: stop at the first spanning pair */ long q = 1; for (int i = 0; i < k; i++) q *= p; long Q = q * q, n = q + 1;
    int32_t *ex = malloc((Q - 1) * sizeof(int32_t)), *lg = malloc(Q * sizeof(int32_t));
    FILE *f = fopen(argv[3], "rb"); if (!f || fread(ex, sizeof(int32_t), Q - 1, f) != (size_t)(Q - 1)) return 2; fclose(f);
    for (long i = 0; i < Q - 1; i++) lg[ex[i]] = (int32_t)i;
    signed char *S = malloc(n * n);
    for (long i = 0; i < n; i++) for (long j = 0; j < n; j++) {
        long a = ex[(i + q * j) % (Q - 1)], b = ex[(q * i + j) % (Q - 1)], d = 0, m = 1;          /* d = a - b, digitwise mod p */
        for (int t = 0; t < 2 * k; t++) { long da = (a / m) % p, db = (b / m) % p; d += ((da - db + p) % p) * m; m *= p; }
        if (!d) { S[i * n + j] = 0; continue; }
        long e = ((long)lg[d] - (q + 1) / 2) % (Q - 1); if (e < 0) e += Q - 1;
        if (e % (q + 1)) { fprintf(stderr, "not in F\n"); return 3; }
        S[i * n + j] = ((e / (q + 1)) & 1) ? -1 : 1;
    }
    uint64_t *Mx = malloc(n * n * sizeof(uint64_t)); long bad = 0, pairs = 0;
    for (long A2 = 2; A2 < n; A2 += 2) {
        long r0 = 0;
        for (int which = 0; which < 2; which++) { long A = which ? A2 : 0;
            for (long B = 1; B < n; B += 2, r0++) for (long v = 0; v < n; v++) { int h = S[A * n + v] * S[v * n + B]; Mx[r0 * n + v] = h == 0 ? 0 : (h == 1 ? 1 : P - 1); } }
        long rank = 0;
        for (long c = 0; c < n && rank < n; c++) {
            long piv = -1; for (long i = rank; i < n; i++) if (Mx[i * n + c]) { piv = i; break; }
            if (piv < 0) continue;
            if (piv != rank) for (long v = 0; v < n; v++) { uint64_t t = Mx[rank * n + v]; Mx[rank * n + v] = Mx[piv * n + v]; Mx[piv * n + v] = t; }
            uint64_t inv = pw(Mx[rank * n + c], P - 2);
            for (long v = c; v < n; v++) Mx[rank * n + v] = Mx[rank * n + v] * inv % P;
            for (long i = rank + 1; i < n; i++) { uint64_t fct = Mx[i * n + c]; if (!fct) continue; uint64_t ng = P - fct;
                for (long v = c; v < n; v++) Mx[i * n + v] = (Mx[i * n + v] + ng * Mx[rank * n + v]) % P; }
            rank++;
        }
        pairs++; if (rank != q) { bad++; if (bad <= 8) fprintf(stderr, "   q=%ld: A'=%ld rank %ld\n", q, A2, rank); }
        if (first && rank == q) { printf("q=%ld: spanning pair (0,%ld) found after %ld pairs: PASS\n", q, A2, pairs); return 0; }
    }
    printf("q=%ld: pairs (0,A') tested: %ld; spanning: %ld; not spanning: %ld; %s\n", q, pairs, pairs - bad, bad, pairs - bad > 0 ? (bad ? "PASS (weak form only)" : "PASS") : "FAIL");
    return 0;
}
