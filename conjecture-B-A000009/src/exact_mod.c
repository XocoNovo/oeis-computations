/* Seconde methode de verification de (B), independante de check_b :
   reconstruction EXACTE de p(n) et q(n) par restes chinois (FLINT fmpz_comb)
   a partir de R residus, puis r = p(n) mod q(n).
   Rigueur : 0 < q(n) <= p(n) < exp(pi sqrt(2n/3)) < M = l_0 ... l_{R-1}.
   Violation de (B) en n  <=>  r in {0, 1, q-1}.
   Affiche aussi les n ou d(n) = min(r, q-r)/q est le plus petit (cas les plus serres)
   et l'histogramme de log10 d(n) (sous equirepartition, P(d < x) = 2x).
   Usage : exact_mod n0 n1 R dir > sortie */
#include "common.h"
/* BASE (variable d'environnement) : indice n du premier residu stocke (0 par defaut) */
static long base_n(void) { const char *b = getenv("BASE"); return b ? atol(b) : 0; }
#include <flint/fmpz.h>
#include <math.h>

#define BLK 65536
#define TOPK 25

int main(int argc, char **argv)
{
    long n0 = atol(argv[1]), n1 = atol(argv[2]); int R = atoi(argv[3]); const char *dir = argv[4];
    ulong pr[NPRIMES_MAX]; make_primes(pr, R);
    double log2M = 0; for (int i = 0; i < R; i++) log2M += log2((double) pr[i]);
    double need = M_PI * sqrt(2.0 * (double) n1 / 3.0) / log(2.0) + 2.0;
    if (log2M < need + 16) { fprintf(stderr, "R trop petit\n"); return 2; }
    fmpz_comb_t comb; fmpz_comb_temp_t ct;
    fmpz_comb_init(comb, pr, R); fmpz_comb_temp_init(ct, comb);
    FILE **fp = malloc(sizeof(FILE *) * R), **fq = malloc(sizeof(FILE *) * R);
    for (int i = 0; i < R; i++) {
        char fn[512];
        snprintf(fn, sizeof fn, "%s/p_%03d.bin", dir, i); fp[i] = fopen(fn, "rb");
        snprintf(fn, sizeof fn, "%s/q_%03d.bin", dir, i); fq[i] = fopen(fn, "rb");
        if (!fp[i] || !fq[i]) { perror(fn); return 1; }
    }
    ulong *bp = malloc(sizeof(ulong) * R * BLK), *bq = malloc(sizeof(ulong) * R * BLK);
    ulong resp[NPRIMES_MAX], resq[NPRIMES_MAX];
    fmpz_t p, q, r, t; fmpz_init(p); fmpz_init(q); fmpz_init(r); fmpz_init(t);
    double topd[TOPK]; long topn[TOPK]; for (int i = 0; i < TOPK; i++) { topd[i] = 2; topn[i] = -1; }
    long hist[40] = {0}; long violations = 0;
    for (long b0 = n0; b0 <= n1; b0 += BLK) {
        long cnt = (n1 - b0 + 1 < BLK) ? n1 - b0 + 1 : BLK;
        for (int i = 0; i < R; i++) {
            fseek(fp[i], (b0 - base_n()) * 8, SEEK_SET); fseek(fq[i], (b0 - base_n()) * 8, SEEK_SET);
            if (fread(bp + (size_t) i * BLK, 8, cnt, fp[i]) != (size_t) cnt ||
                fread(bq + (size_t) i * BLK, 8, cnt, fq[i]) != (size_t) cnt) return 1;
        }
        for (long t0 = 0; t0 < cnt; t0++) {
            long n = b0 + t0;
            for (int i = 0; i < R; i++) { resp[i] = bp[(size_t) i * BLK + t0]; resq[i] = bq[(size_t) i * BLK + t0]; }
            fmpz_multi_CRT_ui(p, resp, comb, ct, 0);
            fmpz_multi_CRT_ui(q, resq, comb, ct, 0);
            fmpz_fdiv_r(r, p, q);
            fmpz_sub(t, q, r);
            int viol = fmpz_is_zero(r) || fmpz_is_one(r) || fmpz_is_one(t);
            if (viol) { violations++; printf("VIOLATION %ld\n", n); }
            if (fmpz_cmp(t, r) < 0) fmpz_swap(t, r);   /* r = distance au multiple le plus proche */
            slong er, eq; double mr = fmpz_get_d_2exp(&er, r), mq = fmpz_get_d_2exp(&eq, q);
            double d = fmpz_is_zero(r) ? 0.0 : ldexp(mr / mq, (int) (er - eq));
            int h = (d <= 0) ? 39 : (int) floor(-log10(d)); if (h > 39) h = 39; hist[h]++;
            if (d < topd[TOPK - 1]) {
                int k = TOPK - 1;
                while (k > 0 && topd[k - 1] > d) { topd[k] = topd[k - 1]; topn[k] = topn[k - 1]; k--; }
                topd[k] = d; topn[k] = n;
            }
        }
        if (((b0 - n0) / BLK) % 64 == 0) { fprintf(stderr, "n = %ld\n", b0); fflush(stdout); }
    }
    printf("RANGE %ld %ld R=%d violations=%ld\n", n0, n1, R, violations);
    for (int h = 0; h < 40; h++) if (hist[h]) printf("HIST 1e-%d < d <= 1e-%d : %ld\n", h + 1, h, hist[h]);
    for (int k = 0; k < TOPK; k++) if (topn[k] >= 0) printf("TOP n=%ld d=%.6e\n", topn[k], topd[k]);
    return 0;
}
