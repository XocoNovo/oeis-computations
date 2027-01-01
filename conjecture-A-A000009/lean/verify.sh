#!/bin/bash
# Checks the whole certificate with the Lean kernel. Needs about 11 GB of free memory.
#   lake exe cache get      (once: downloads the compiled Mathlib)
#   ./verify.sh             (JOBS=4 ./verify.sh runs the small modules 4 at a time)
# Each module is compiled in its own process, so that the memory is released in between.
set -u
cd "$(dirname "$0")"; mkdir -p out logs; export JOBS=${JOBS:-1}
compile() { s=$(date +%s); if LEAN_PATH="$LP:out" lean -DElab.async=false -R . -o "out/$1.olean" "$1.lean" > "logs/$1.txt" 2>&1
  then echo "$1: ok, $(( $(date +%s)-s )) s"; else echo "$1: FAILED, see logs/$1.txt"; return 1; fi; }
export -f compile
LP=$(lake env printenv LEAN_PATH) || exit 1; export LP
for m in CompDefs Data KDefs; do compile $m || exit 1; done
ls K_nd_*.lean | sed 's/\.lean$//' | xargs -P "$JOBS" -I{} bash -c 'compile {}' || exit 1
for m in $(ls K_h_*.lean | sed 's/\.lean$//') NdAll Kern A9 Scale Final; do compile $m || exit 1; done
grep axioms logs/Final.txt
if grep -lE "declaration uses .?sorry" logs/*.txt; then echo "sorry found"; exit 1; fi
