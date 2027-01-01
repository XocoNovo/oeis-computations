/* Verification de la conjecture (B) sur [n0, n1] a partir des residus
   p(n) mod l_i, q(n) mod l_i (fichiers de series_residues).

   Pour eps in {-1, 0, +1} : si q(n) | p(n) - eps, le quotient
   T = (p(n) - eps)/q(n) est un entier avec 0 <= T <= p(n) + 1 < M,
   M = l_0 ... l_{R-1}, grace a la borne elementaire p(n) < exp(pi sqrt(2n/3))
   (Apostol, Introduction to Analytic Number Theory, th. 14.5) et q(n) >= 1.
   On reconstruit par restes chinois (Garner, sans grands entiers) l'unique
   T* dans [0, M) avec T* = (p - eps) q^{-1} mod l_i, puis on teste
   T* q = p - eps modulo S premiers supplementaires.  Si q | p - eps alors
   T* = T et le test passe partout ; donc un echec sur un seul premier
   supplementaire PROUVE que q(n) ne divise pas p(n) - eps.
   Les n ou le test passe partout ("candidats") ou ou q(n) = 0 mod l_i
   ("non resolus") sont listes pour un examen exact.

   Usage : check_b N n0 n1 R S dir > sortie */
#include "common.h"
/* BASE (variable d'environnement) : indice n du premier residu stocke (0 par defaut) */
static long base_n(void) { const char *b = getenv("BASE"); return b ? atol(b) : 0; }
#include <math.h>
#include <string.h>

#define BLK 65536
/* x < 2^62 et l > 2^62 - 2^34 > 2^61 : x mod l en une soustraction */
static inline ulong red(ulong x, ulong l) { return x >= l ? x - l : x; }

int main(int argc, char **argv)
{
    if (argc != 7) { fprintf(stderr, "usage: %s N n0 n1 R S dir\n", argv[0]); return 1; }
    long N = atol(argv[1]), n0 = atol(argv[2]), n1 = atol(argv[3]);
    int R = atoi(argv[4]), S = atoi(argv[5]); const char *dir = argv[6];
    int T = R + S;
    ulong pr[NPRIMES_MAX], pinv[NPRIMES_MAX];
    make_primes(pr, T);
    for (int i = 0; i < T; i++) pinv[i] = n_preinvert_limb(pr[i]);

    /* garde-fou de rigueur : log2 M > log2 exp(pi sqrt(2 n1 / 3)) + 2 */
    double log2M = 0; for (int i = 0; i < R; i++) log2M += log2((double) pr[i]);
    double need = M_PI * sqrt(2.0 * (double) n1 / 3.0) / log(2.0) + 2.0;
    fprintf(stderr, "log2 M = %.1f, besoin = %.1f\n", log2M, need);
    if (log2M < need + 16) { fprintf(stderr, "R trop petit\n"); return 2; }

    /* Cg[j] = (l_0 ... l_{j-1})^{-1} mod l_j */
    ulong *Cg = malloc(sizeof(ulong) * R);
    for (int j = 0; j < R; j++) {
        ulong prod = 1;
        for (int k = 0; k < j; k++) prod = n_mulmod2_preinv(prod, pr[k] % pr[j], pr[j], pinv[j]);
        Cg[j] = n_invmod(prod, pr[j]);
    }
    FILE **fp = malloc(sizeof(FILE *) * T), **fq = malloc(sizeof(FILE *) * T);
    for (int i = 0; i < T; i++) {
        char fn[512];
        snprintf(fn, sizeof fn, "%s/p_%03d.bin", dir, i); fp[i] = fopen(fn, "rb");
        snprintf(fn, sizeof fn, "%s/q_%03d.bin", dir, i); fq[i] = fopen(fn, "rb");
        if (!fp[i] || !fq[i]) { perror(fn); return 1; }
    }
    (void) N;
    ulong *bp = malloc(sizeof(ulong) * T * BLK), *bq = malloc(sizeof(ulong) * T * BLK);
    ulong c[NPRIMES_MAX];
    long certified = 0, candidates = 0, unresolved = 0;
    for (long b0 = n0; b0 <= n1; b0 += BLK) {
        long cnt = (n1 - b0 + 1 < BLK) ? n1 - b0 + 1 : BLK;
        for (int i = 0; i < T; i++) {
            fseek(fp[i], (b0 - base_n()) * 8, SEEK_SET); fseek(fq[i], (b0 - base_n()) * 8, SEEK_SET);
            if (fread(bp + (size_t) i * BLK, 8, cnt, fp[i]) != (size_t) cnt ||
                fread(bq + (size_t) i * BLK, 8, cnt, fq[i]) != (size_t) cnt) {
                fprintf(stderr, "lecture courte a %ld\n", b0); return 1; }
        }
        for (long t = 0; t < cnt; t++) {
            long n = b0 + t;
            ulong qinv[NPRIMES_MAX]; int bad = 0;
            for (int i = 0; i < R; i++) {
                ulong qi = bq[(size_t) i * BLK + t];
                if (qi == 0) { bad = 1; break; }
                qinv[i] = n_invmod(qi, pr[i]);
            }
            if (bad) { unresolved++; printf("UNRESOLVED %ld\n", n); continue; }
            for (int eps = -1; eps <= 1; eps++) {
                /* residus du quotient candidat, puis chiffres de Garner */
                for (int j = 0; j < R; j++) {
                    ulong l = pr[j], pj = bp[(size_t) j * BLK + t];
                    ulong a = (eps == 1) ? (pj == 0 ? l - 1 : pj - 1)
                            : (eps == -1) ? (pj + 1 == l ? 0 : pj + 1) : pj;
                    ulong tj = n_mulmod2_preinv(a, qinv[j], l, pinv[j]);
                    /* v = c_0 + c_1 l_0 + ... + c_{j-1} l_0...l_{j-2} mod l_j (Horner) */
                    ulong v = 0;
                    for (int k = j - 1; k >= 0; k--) {
                        ulong lk = red(pr[k], l), ck = red(c[k], l);
                        v = n_mulmod2_preinv(v, lk, l, pinv[j]);
                        v = n_addmod(v, ck, l);
                    }
                    c[j] = n_mulmod2_preinv(n_submod(tj, v, l), Cg[j], l, pinv[j]);
                }
                /* test modulo les premiers supplementaires */
                int pass = 1;
                for (int s = R; s < T && pass; s++) {
                    ulong l = pr[s], v = 0;
                    for (int k = R - 1; k >= 0; k--) {
                        v = n_mulmod2_preinv(v, red(pr[k], l), l, pinv[s]);
                        v = n_addmod(v, red(c[k], l), l);
                    }
                    ulong ps = bp[(size_t) s * BLK + t], qs = bq[(size_t) s * BLK + t];
                    ulong a = (eps == 1) ? (ps == 0 ? l - 1 : ps - 1)
                            : (eps == -1) ? (ps + 1 == l ? 0 : ps + 1) : ps;
                    if (n_mulmod2_preinv(v, qs, l, pinv[s]) != a) pass = 0;
                }
                if (pass) { candidates++; printf("CANDIDATE %ld eps=%d\n", n, eps); }
                else certified++;
            }
        }
        if (((b0 - n0) / BLK) % 128 == 0) { fprintf(stderr, "n = %ld\n", b0); fflush(stdout); }
    }
    printf("RANGE %ld %ld R=%d S=%d certified_pairs=%ld candidates=%ld unresolved_n=%ld\n",
           n0, n1, R, S, certified, candidates, unresolved);
    return 0;
}
