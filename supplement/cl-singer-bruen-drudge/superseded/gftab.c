/* gftab p n out.bin -- exp table of F_{p^n}: finds a primitive polynomial x^n = sum red[i] x^i and writes exp[i] = x^i (i = 0..Q-2)
   as int32, elements coded by base-p digits (digit i = coefficient of x^i).  Line 1 of stdout: the polynomial. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int p, n, red[64];
static void mul(const int *a, const int *b, int *c) {
    int t[128]; memset(t, 0, sizeof t);
    for (int i = 0; i < n; i++) if (a[i]) for (int j = 0; j < n; j++) t[i + j] = (t[i + j] + a[i] * b[j]) % p;
    for (int d = 2 * n - 2; d >= n; d--) if (t[d]) { int v = t[d]; t[d] = 0; for (int i = 0; i < n; i++) t[d - n + i] = (t[d - n + i] + v * red[i]) % p; }
    memcpy(c, t, n * sizeof(int));
}
static void powx(uint64_t e, int *r) {
    int b[64], t[64]; memset(r, 0, 64 * sizeof(int)); r[0] = 1; memset(b, 0, sizeof b); b[1 % n] = 1; if (n == 1) b[0] = red[0];
    while (e) { if (e & 1) { mul(r, b, t); memcpy(r, t, n * sizeof(int)); } mul(b, b, t); memcpy(b, t, n * sizeof(int)); e >>= 1; }
}
static int isone(const int *r) { if (r[0] != 1) return 0; for (int i = 1; i < n; i++) if (r[i]) return 0; return 1; }
int main(int argc, char **argv) {
    p = atoi(argv[1]); n = atoi(argv[2]); uint64_t Q = 1; for (int i = 0; i < n; i++) Q *= p;
    uint64_t pf[32]; int npf = 0; uint64_t m = Q - 1;
    for (uint64_t r = 2; r * r <= m; r++) if (m % r == 0) { pf[npf++] = r; while (m % r == 0) m /= r; }
    if (m > 1) pf[npf++] = m;
    int r[64]; uint64_t c;
    for (c = 1; c < Q; c++) {
        uint64_t v = c; for (int i = 0; i < n; i++) { red[i] = v % p; v /= p; }
        if (!red[0]) continue;
        powx(Q - 1, r); if (!isone(r)) continue;
        int ok = 1; for (int i = 0; i < npf && ok; i++) { powx((Q - 1) / pf[i], r); if (isone(r)) ok = 0; }
        if (ok) break;
    }
    if (c == Q) return 1;
    printf("x^%d =", n); for (int i = 0; i < n; i++) if (red[i]) printf(" + %d x^%d", red[i], i); printf("\n");
    int32_t *e = malloc((Q - 1) * sizeof(int32_t)); int d[64]; memset(d, 0, sizeof d); d[0] = 1;
    for (uint64_t i = 0; i < Q - 1; i++) {
        uint64_t v = 0; for (int j = n - 1; j >= 0; j--) v = v * p + d[j]; e[i] = (int32_t)v;
        int top = d[n - 1]; for (int j = n - 1; j > 0; j--) d[j] = d[j - 1]; d[0] = 0;
        if (top) for (int j = 0; j < n; j++) d[j] = (d[j] + top * red[j]) % p;
    }
    if (!isone(d)) return 2;
    FILE *f = fopen(argv[3], "wb"); fwrite(e, sizeof(int32_t), Q - 1, f); fclose(f); return 0;
}
