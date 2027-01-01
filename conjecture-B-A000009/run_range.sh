#!/bin/bash
# Checks conjecture (B) for LO <= n <= HI.   usage: run_range.sh LO HI NPRIMES WORKDIR
# Needs FLINT >= 3.0, GMP, MPFR (Ubuntu 24.04: apt install libflint-dev libgmp-dev libmpfr-dev).
# NPRIMES used here: 192 up to 1e7, 270 up to 2e7, 330 up to 3e7, 380 up to 4e7 (the programs refuse if it is too small).
# JOBS (default 2) processes at a time; about 5 GB of memory each at HI = 2e7.
set -e
LO=$1; HI=$2; NP=$3; W=$4; J=${JOBS:-2}; S=$(cd "$(dirname "$0")/src" && pwd)
mkdir -p "$W/residues"; cd "$W"
for p in series_residues exact_mod check_b exact_check; do gcc -O2 -march=native -o $p "$S/$p.c" -lflint -lmpfr -lgmp -lm; done
# 1. p(n), q(n) modulo NP primes of 62 bits
seq 0 $((NP-1)) | xargs -P "$J" -I{} sh -c './series_residues '"$HI"' {} $(({}+1)) residues '"$LO"' 2>/dev/null'
export BASE=$LO
# 2. method 1 (exact reconstruction) and method 2 (quotient test)
./exact_mod $LO $HI $NP residues > exact_mod.txt 2>/dev/null &  A=$!
./check_b $HI $LO $HI $((NP-2)) 2 residues > check_b.txt 2>/dev/null & B=$!
wait $A; wait $B
# 3. independent exact values (Hardy-Ramanujan-Rademacher) at the end points, the middle and the tightest case
./exact_check residues $NP $LO $(((LO+HI)/2)) $HI $(sed -n 's/^TOP n=\([0-9]*\) .*/\1/p' exact_mod.txt | head -1) > exact_check.txt
grep -E "RANGE|VIOLATION|TOP" exact_mod.txt | head -12; cat check_b.txt exact_check.txt
