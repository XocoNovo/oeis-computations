# Sun's conjecture (A): sums of strict partition numbers

Let q(m) be the number of partitions of m into distinct parts ([A000009](https://oeis.org/A000009)).
Zhi-Wei Sun conjectured (14 Apr 2023) that every n ≥ 1 is a sum of values q(m) in which no term divides another.
The OEIS entry, read on 1 January 2027, records a check for n ≤ 1350.

| Range | Largest index m | Evidence |
|---|---|---|
| 1 ≤ n ≤ 4.556·10³⁴⁹ | 200,000 | Lean 4 proof ([`lean/`](lean)) |
| 1 ≤ n ≤ 2.038·10⁵⁵⁴ | 500,000 | Computation ([`reserve/`](reserve)), no Lean proof |

These ranges are finite. The conjecture itself stays open.

## Method

1. Every n ≤ 147 is handled by exhaustive search.
2. Keep values q(m), starting at q(12) = 15, so that none divides another (a "primitive reserve").
   Subset sums of the first 19 values cover every integer in [148, 8534].
3. If all of [148, H] is covered and a new value t satisfies t ≤ H − 147, then all of [148, H + t] is covered. Apply this to each further value.

The primitive reserve approach was proposed by @lbj-sketch on [lefttosolve](https://lefttosolve.com/p/oeis-a000009), where
@yaksetig had already checked the same construction in Lean up to 1.92·10⁹⁷ (note 2987087). Our Lean result was announced there as note 3115334.

## Lean proof

The statement proved in [`lean/Final.lean`](lean/Final.lean), where `HI` is an explicit 350-digit number in `Data.lean`:

```lean
theorem A9.conjA_upto (n : ℕ) (hn : 0 < n) (hHI : n ≤ HI) :
    ∃ k : ℕ, ∃ terms : Fin k → ℕ,
      (∀ i, ∃ m : ℕ, 0 < m ∧ terms i = (Nat.Partition.distincts m).card) ∧
      (∑ i, terms i) = n ∧ (∀ i j, i ≠ j → ¬ terms i ∣ terms j)
```

It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

To check it you need [elan](https://github.com/leanprover/elan) (Lean 4.33.1 is then selected automatically), about 8 GB of disk and about 11 GB of free memory:

```
cd lean
lake exe cache get
./verify.sh
```

The last line should list the three axioms above. `generate_data.py` produced `Data.lean` and the `K_nd_*.lean` and `NdAll.lean` files
(`python3 generate_data.py 200000 2000 Data.lean 150000`, needs python-flint). It does not have to be trusted, since Lean checks its output.

How it works: Mathlib's pentagonal number theorem gives Q(x)E(x) = E(x²). One integer packs all q(m) for m < 200,000 in base 2¹¹⁶⁵.
The kernel checks the identity on that integer, and a proved induction shows that its digits are exactly the values q(m).

## Computation up to 2.038·10⁵⁵⁴

- `reserve.c` computes q(m) by the pentagonal recurrence and builds the reserve (GMP; 5 minutes on 4 cores for index 500,000).
- `check.py` checks the result independently: q(m) from a power series quotient (python-flint), divisibility with Python integers.
  It took 52 minutes for index 500,000 and tested 9,138,776,415 pairs, with no division.
- `small.py` covers 1 ≤ n ≤ 147.
- `idx*.txt` list the indices kept: 56,548 up to 200,000 and 135,195 up to 500,000. `run*.out` and `check*.out` are the original outputs.

```
cd reserve
gcc -O2 -fopenmp -o reserve reserve.c -lgmp && ./reserve 200000 my_idx.txt && cmp my_idx.txt idx200000.txt
python3 check.py 200000 idx200000.txt
```
