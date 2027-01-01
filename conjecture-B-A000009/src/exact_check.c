/* Controle independant par valeurs exactes.
   p(n) : formule de Hardy-Ramanujan-Rademacher (FLINT, partitions_fmpz_ui).
   q(n) : identite Q(x) = E(x^2) P(x), soit q(n) = sum_j (-1)^j p(n - j(3j-1)), j in Z.
   Pour chaque n donne : compare p(n), q(n) aux residus des fichiers (si dir != "-"),
   et affiche r = p(n) mod q(n) et la distance relative min(r, q-r)/q.
   Usage : exact_check dir nprimes n1 n2 ... */
#include "common.h"
/* BASE (variable d'environnement) : indice n du premier residu stocke (0 par defaut) */
static long base_n(void) { const char *b = getenv("BASE"); return b ? atol(b) : 0; }
#include <flint/fmpz.h>
#include <flint/partitions.h>
#include <string.h>
#include <math.h>

int main(int argc, char **argv)
{
    const char *dir = argv[1]; int np = atoi(argv[2]);
    ulong pr[NPRIMES_MAX]; make_primes(pr, np);
    fmpz_t p, q, t, r;
    fmpz_init(p); fmpz_init(q); fmpz_init(t); fmpz_init(r);
    for (int a = 3; a < argc; a++) {
        long n = atol(argv[a]);
        partitions_fmpz_ui(p, n);
        fmpz_zero(q);
        for (long j = 0;; j++) {
            long e1 = j * (3 * j - 1), e2 = j * (3 * j + 1);   /* j et -j */
            if (e1 > n) break;
            partitions_fmpz_ui(t, n - e1);
            if (j % 2) fmpz_sub(q, q, t); else fmpz_add(q, q, t);
            if (j > 0 && e2 <= n) {
                partitions_fmpz_ui(t, n - e2);
                if (j % 2) fmpz_sub(q, q, t); else fmpz_add(q, q, t);
            }
        }
        int mism = 0;
        if (strcmp(dir, "-") != 0) {
            for (int i = 0; i < np; i++) {
                char fn[512]; ulong vp, vq;
                snprintf(fn, sizeof fn, "%s/p_%03d.bin", dir, i);
                FILE *f = fopen(fn, "rb"); fseek(f, (n - base_n()) * 8, SEEK_SET);
                if (fread(&vp, 8, 1, f) != 1) return 1; fclose(f);
                snprintf(fn, sizeof fn, "%s/q_%03d.bin", dir, i);
                f = fopen(fn, "rb"); fseek(f, (n - base_n()) * 8, SEEK_SET);
                if (fread(&vq, 8, 1, f) != 1) return 1; fclose(f);
                if (fmpz_fdiv_ui(p, pr[i]) != vp || fmpz_fdiv_ui(q, pr[i]) != vq) mism++;
            }
        }
        fmpz_fdiv_r(r, p, q);
        fmpz_sub(t, q, r);
        if (fmpz_cmp(t, r) < 0) fmpz_set(r, t);       /* distance au multiple le plus proche */
        /* distance relative : r / q, calculee via mantisses */
        slong er, eq; double mr = fmpz_get_d_2exp(&er, r), mq = fmpz_get_d_2exp(&eq, q);
        double rel = (fmpz_is_zero(r)) ? 0.0 : ldexp(mr / mq, (int)(er - eq));
        printf("n=%ld bits_p=%ld bits_q=%ld residue_mismatches=%d/%d dist_rel=%.6e\n",
               n, (long) fmpz_bits(p), (long) fmpz_bits(q), mism, np, rel);
        fflush(stdout);
    }
    return 0;
}
