/* Calcule p(n) et q(n) modulo un premier l pour 0 <= n <= N :
     P(x) = 1/E(x),  Q(x) = E(x^2) * P(x),  E(x) = prod (1 - x^k)
   (E par le theoreme pentagonal d'Euler).
   Ecrit dir/p_III.bin et dir/q_III.bin (uint64 little-endian, N+1 valeurs).
   Usage : series_residues N i_debut i_fin dir [n_start]  (premiers d'indices [i_debut, i_fin) ;
   seuls les n >= n_start sont ecrits, le fichier commence a n_start) */
#include "common.h"
#include <flint/nmod_poly.h>

static void set_E(nmod_poly_t E, slong len, ulong scale)   /* E(x^scale) tronque a len */
{
    nmod_poly_zero(E);
    for (slong j = 0;; j++) {
        /* exposants j(3j-1)/2 et j(3j+1)/2, signe (-1)^j */
        slong e1 = j * (3 * j - 1) / 2 * scale, e2 = j * (3 * j + 1) / 2 * scale;
        if (e1 >= len) break;
        ulong s = (j % 2 == 0) ? 1 : E->mod.n - 1;
        nmod_poly_set_coeff_ui(E, e1, s);
        if (j > 0 && e2 < len) nmod_poly_set_coeff_ui(E, e2, s);
    }
}

int main(int argc, char **argv)
{
    if (argc != 5 && argc != 6) { fprintf(stderr, "usage: %s N i0 i1 dir [n_start]\n", argv[0]); return 1; }
    slong nstart = (argc == 6) ? atol(argv[5]) : 0;
    slong N = atol(argv[1]); int i0 = atoi(argv[2]), i1 = atoi(argv[3]);
    const char *dir = argv[4];
    ulong pr[NPRIMES_MAX]; make_primes(pr, i1);
    slong len = N + 1;
    for (int i = i0; i < i1; i++) {
        nmod_poly_t E, E2, P, Q;
        nmod_poly_init(E, pr[i]); nmod_poly_init(E2, pr[i]);
        nmod_poly_init(P, pr[i]); nmod_poly_init(Q, pr[i]);
        set_E(E, len, 1);
        nmod_poly_inv_series(P, E, len);
        nmod_poly_clear(E);
        set_E(E2, len, 2);
        nmod_poly_mullow(Q, E2, P, len);
        nmod_poly_clear(E2);
        char fn[512];
        for (int w = 0; w < 2; w++) {
            nmod_poly_struct *S = w ? Q : P;
            snprintf(fn, sizeof fn, "%s/%c_%03d.bin", dir, w ? 'q' : 'p', i);
            FILE *f = fopen(fn, "wb");
            if (!f) { perror(fn); return 1; }
            ulong zero = 0;
            for (slong k = nstart; k < len; k++) {
                ulong c = (k < S->length) ? S->coeffs[k] : zero;
                fwrite(&c, 8, 1, f);
            }
            fclose(f);
        }
        nmod_poly_clear(P); nmod_poly_clear(Q);
        fprintf(stderr, "prime %d done\n", i);
    }
    return 0;
}
