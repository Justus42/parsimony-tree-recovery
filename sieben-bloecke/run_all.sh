#!/bin/bash
# Every computation behind BEWEIS.md.  usage: ./run_all.sh [5|6|7 ...]     needs g++ with OpenMP, python3, numpy
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O3 -march=native -ffp-contract=off -fopenmp kernel.cpp -o "$B/kernel"
g++ -O3 -march=native -fopenmp finite.cpp -o "$B/finite"
K0=14
for m in "${@:-5 6 7}"; do for m in $m; do
  python3 pairs.py $m | cmp - pairs_$m.txt
  echo "m=$m: $(wc -l < pairs_$m.txt) pairs"
  "$B/kernel" tail $m 0.4 0.54 0.5 $K0 pairs_$m.txt
  "$B/kernel" middle $m 0.13 0.4 54 0.5 $K0 pairs_$m.txt
  "$B/kernel" middle $m 0.4 0.54 28 0 $K0 pairs_$m.txt
  "$B/kernel" small $m 0.13 52 0.5 $K0 pairs_$m.txt
  "$B/finite" $m 1 $((K0-1)) pairs_$m.txt
  if [ $m = 7 ]; then "$B/finite" 7 1 1 pairs_7.txt 7; fi
done; done
python3 selftest.py "$B/finite"
