#!/bin/sh
# Random larger rearrangements in the limit; four runs in parallel, about five minutes in total.
set -e
BIN=$(mktemp)
g++ -O3 -march=native -mprefer-vector-width=512 -ffast-math -fopenmp-simd -std=c++17 limit_search.cpp -o "$BIN"
python3 sample_shapes.py 10 0,1,2,3 70 1 | "$BIN" 4 1 far > ergebnisse/sample_m10_0123_far.txt &
python3 sample_shapes.py 10 0,2 70 2 | "$BIN" 4 2 far > ergebnisse/sample_m10_02_far.txt &
python3 sample_shapes.py 11 0,2 28 3 | "$BIN" 10 3 far > ergebnisse/sample_m11_02_far.txt &
python3 sample_shapes.py 10 0,1,2,3 70 4 | "$BIN" 4 4 > ergebnisse/sample_m10_0123_all.txt &
wait
rm "$BIN"
