# Sun's conjecture (B): q(n) against p(n)

Let p(n) be the number of partitions of n ([A000041](https://oeis.org/A000041)) and q(n) the number of partitions into distinct parts ([A000009](https://oeis.org/A000009)).
Zhi-Wei Sun conjectured (20 May 2023) that for n > 7, q(n) divides none of p(n) − 1, p(n), p(n) + 1.

**Result: no counterexample for 8 ≤ n ≤ 4·10⁷.** This is numerical evidence on a finite range, not a proof.
The OEIS entry, read on 1 January 2027, records checks up to 10⁵ (Sun) and 2·10⁶ (Kotesovec).
A check up to 4·10⁷ has been attributed to MathOverflow question 444761, but we could not find it there.

| Range | Primes | Violations | Pairs (n, e) excluded | Tightest n | Distance d |
|---|---|---|---|---|---|
| [8, 10⁷] | 192 | 0 | 29,999,979 | 8,044,605 | 5.7·10⁻⁸ |
| ]10⁷, 2·10⁷] | 270 | 0 | 30,000,000 | 17,360,861 | 3.9·10⁻⁹ |
| ]2·10⁷, 3·10⁷] | 330 | 0 | 30,000,000 | 23,064,030 | 2.4·10⁻⁸ |
| ]3·10⁷, 4·10⁷] | 380 | 0 | 30,000,000 | 34,800,718 | 1.6·10⁻⁸ |

Here e is −1, 0 or 1, and d is the distance from p(n) to the nearest multiple of q(n), divided by q(n).
The counts of small d match what random remainders would give.

`results/range-1` and `results/range-2` hold the original outputs for n ≤ 2·10⁷. For the last two ranges only the figures above are given here;
the original outputs and about 110 GB of residues are kept and can be requested.

## Method

1. `series_residues.c` computes p(n) and q(n) modulo many 62-bit primes, from P = 1/E(x) and Q = E(x²)P(x), with E the pentagonal series (FLINT).
2. Since 0 < q(n) ≤ p(n) < exp(π√(2n/3)) (Apostol, *Introduction to Analytic Number Theory*, Th. 14.5), enough primes determine both numbers.
   The programs refuse to run if the product of the primes is too small.
3. Test 1, `exact_mod.c`: rebuild p(n) and q(n) exactly and look at p(n) mod q(n).
4. Test 2, `check_b.c`: for each e, rebuild the only possible quotient (p(n) − e)/q(n) from all but two primes, then test it on the last two. A failure proves non-divisibility.
5. `exact_check.c`: compare the residues with exact values from the Hardy-Ramanujan-Rademacher formula at a few dozen values of n per range. No mismatch.

Limit: both tests read the same residues, and those are compared with independent exact values only at the sampled n.

## Running it

```
./run_range.sh 1 20000 12 /tmp/small            # seconds
./run_range.sh 10000001 20000000 270 /data/range2   # several hours, 43 GB of disk
```

The small run starts at n = 1 on purpose: it must report violations for n = 1, ..., 7 and nothing else, with 13 candidates in test 2, which are the 13 true divisibilities.
`src/brute_small.py 3000` repeats the check with plain Python integers.

`run_range.sh` is a simplified launcher written for this repository. The ranges above were run with separate scripts calling the same programs
(for the first range, an earlier version without the option to start at a given n).
The result up to 4·10⁷ was announced on [lefttosolve](https://lefttosolve.com/p/oeis-a000009) as note 3177021.
