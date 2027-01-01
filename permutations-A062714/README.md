# Short words containing every permutation (OEIS A062714)

[A062714](https://oeis.org/A062714)(n) is the minimal length of a sequence over {1, ..., n} that contains every permutation
of 1, ..., n as a subsequence (the terms need not be adjacent).

| n | Length here | Previous bound in OEIS | Word |
|---|---|---|---|
| 13 | **143** | 144 | [`words/n13_L143.txt`](words/n13_L143.txt) |
| 14 | **167** | 169 | [`words/n14_L167.txt`](words/n14_L167.txt) |
| 15 | **194** | 196 | [`words/n15_L194.txt`](words/n15_L194.txt) |

The previous bounds are due to Kumar Aman (10 Nov 2026), as listed in the OEIS entry read on 1 January 2027.
These are upper bounds only. Searches one term shorter found nothing (94 runs at 142, 59 at 166, 198 at 193), which proves nothing about minimality.

## Checking

**Exact test, about a second per word.** For each subset S of symbols, `verify.py` computes the latest position at which the greedy
embedding of an ordering of S can end. The word contains every permutation exactly when this position exists for the full set.
It prints `UNIVERSEL` if so, `INCOMPLET` otherwise.

```
python3 src/verify.py words/n13_L143.txt 13
```

**Every permutation, one at a time.** `enumerate.cpp` walks through all n! permutations and counts those present and absent.
All three words gave 0 absent: 13! = 6,227,020,800, 14! = 87,178,291,200 and 15! = 1,307,674,368,000.
On 4 cores this takes 8 seconds for n = 13, about 2 minutes for n = 14 and roughly half an hour for n = 15.

```
g++ -O3 -march=native -fopenmp src/enumerate.cpp -o enumerate
./enumerate words/n13_L143.txt 13
```

**No single term can be dropped.** `python3 src/minimality.py words/n13_L143.txt 13` deletes each term in turn and repeats the exact test.
No deletion leaves a complete word, for any of the three.

## How the words were found

Randomised local search: remove one term, count exactly how many permutations are missing for every possible reinsertion,
then pick one at random, favouring low counts, while slowly lowering the temperature.
`hb64.cpp` was used for n = 13 and `hb14.cpp` for n = 14. `rapide.cpp` is a later, faster version of the same method,
used in the unsuccessful search at 193. The word of length 194 came from a close variant of `hb14.cpp` that is not included here.
The symbol count is set at compile time, and the usage line is at the top of each file:

```
g++ -O3 -march=native -DN=13 src/hb64.cpp -o hb64
./hb64 143 402 3600 . 0.055 0.045 120000
```

Runs are random and depend on the seed and settings, so a new run may not find a word.
