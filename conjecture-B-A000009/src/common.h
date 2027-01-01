/* Conjecture (B) de Z.-W. Sun (OEIS A000009) : pour tout n > 7,
   q(n) ne divise ni p(n), ni p(n)-1, ni p(n)+1.
   Outils communs : liste deterministe de premiers de 62 bits. */
#ifndef COMMON_H
#define COMMON_H
#include <flint/flint.h>
#include <flint/ulong_extras.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

#define NPRIMES_MAX 400
/* premiers successifs a partir de 2^62 - 2^34 : tous dans (2^62 - 2^34, 2^62) */
static void make_primes(ulong *pr, int count)
{
    ulong x = (UWORD(1) << 62) - (UWORD(1) << 34);
    for (int i = 0; i < count; i++) {
        x = n_nextprime(x, 1);          /* primalite prouvee */
        if (x >= (UWORD(1) << 62)) { fprintf(stderr, "prime overflow\n"); exit(1); }
        pr[i] = x;
    }
}
#endif
