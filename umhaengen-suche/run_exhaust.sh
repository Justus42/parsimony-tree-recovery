#!/bin/sh
# usage: run_exhaust.sh MODE "M K WHAT" ...     MODE = all (claim D) or leaf (rule R); see exhaust.cpp, patterns.py
# Prints per pattern class: number of patterns, number of violations, the tightest three patterns.
MODE=$1; shift
D=$(mktemp -d); g++ -O3 -march=native -mprefer-vector-width=512 -ffast-math -fopenmp -std=c++17 exhaust.cpp -o "$D/ex"
[ "$MODE" = leaf ] && ARG=leaf || ARG=
for c in "$@"; do
  set -- $c
  python3 patterns.py $1 $2 $3 > "$D/in"
  "$D/ex" $1 $ARG < "$D/in" > "$D/out" 2> /dev/null
  echo "== $MODE blocks=$1 k=$2 sizes $3: $(wc -l < "$D/in") patterns, done $(grep -c minima= "$D/out"), pairs without improving move: $(sed 's/minima=\([0-9]*\).*/\1/' "$D/out" | paste -sd+ | bc)"
  sed 's/.*mingain=/  smallest gain /' "$D/out" | sort -k3 -g | awk '!s[$3]++' | head -3
done
rm -r "$D"
