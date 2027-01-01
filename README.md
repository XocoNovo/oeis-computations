# Computations on OEIS A062714 and A000009

*[Version française](README.fr.md)*

Three computational results, each with its data and the programs needed to check it.

| Folder | Result | Kind of evidence |
|---|---|---|
| [`permutations-A062714`](permutations-A062714) | New upper bounds a(13) ≤ 143, a(14) ≤ 167, a(15) ≤ 194 | Explicit words, checked exactly |
| [`conjecture-A-A000009`](conjecture-A-A000009) | Sun's conjecture on sums of strict partition numbers holds for all 1 ≤ n ≤ 4.556·10³⁴⁹ | Lean 4 proof, standard axioms |
| | The same for all n ≤ 2.038·10⁵⁵⁴ | Computation checked by two programs, no Lean proof |
| [`conjecture-B-A000009`](conjecture-B-A000009) | Sun's conjecture on q(n) and p(n) has no counterexample for 8 ≤ n ≤ 4·10⁷ | Computation, two tests on the same residues |

What these results do not say:

- The three values for [A062714](https://oeis.org/A062714) are upper bounds. Nothing here shows that they are minimal.
- Both conjectures on [A000009](https://oeis.org/A000009) are checked on finite ranges. Neither is proved.

## Quick check

The first two commands need only Python 3 and take seconds:

```
python3 permutations-A062714/src/verify.py permutations-A062714/words/n15_L194.txt 15
python3 conjecture-A-A000009/reserve/small.py
```

Each folder has its own README with the method, the full checks and their cost.

## Authorship

Published by XocoNovo. The programs, the Lean proof and these texts were written and run with the help of Claude (Anthropic).
Program comments and some program output are in French.

## Citing and licence

DOI: [10.5281/zenodo.25880000](https://doi.org/10.5281/zenodo.25880000) (always the latest version; version 1.0.0 is [10.5281/zenodo.25880001](https://doi.org/10.5281/zenodo.25880001)).
See also [`CITATION.cff`](CITATION.cff). Everything here is under the [MIT licence](LICENSE).
