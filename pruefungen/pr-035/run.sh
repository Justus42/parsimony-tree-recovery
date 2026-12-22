#!/bin/bash
# Everything behind pruefungen/pr-035.md, about 3 min on 4 cores.  usage: ./run.sh DIR_OF_sieben-bloecke     needs g++ (OpenMP), python3, numpy
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O3 -march=native -fopenmp exact.cpp -o "$B/exact"
g++ -O3 -march=native -frounding-math -ffp-contract=off -fopenmp kern.cpp -o "$B/kern"
g++ -O3 -march=native -std=c++20 -fopenmp small_cases.cpp -o "$B/small_cases"
echo "== pair lists"; python3 pairs.py "$1" "$B"
echo "== small cases from the definitions"
for a in "5 1" "6 1" "7 1" "8 1" "8 2" "9 2" "11 3 1500 1" "12 3 1000 2" "14 4 200 4" "15 4 150 3"; do "$B/small_cases" $a; done
python3 control_7_blocks.py "$B/own_7.txt"
echo "== formula (1), transition, limit constants"; python3 formula.py "$B"
echo "== estimates for k >= 14"; python3 main_part.py
for m in 4 5 6 7; do
  P=$B/own_$m.txt
  "$B/kern" tail $P $m; "$B/kern" small $P $m
  "$B/kern" middle $P $m 0.1 0.13 12 0.5; "$B/kern" middle $P $m 0.13 0.4 54 0.5; "$B/kern" middle $P $m 0.4 0.54 28 0
done
echo "== controls, must fail"
"$B/kern" middle "$B/own_4.txt" 4 0.13 0.4 54 1.05 | tail -1 || true
"$B/kern" middle "$B/own_5.txt" 5 0.13 0.4 54 3.2 | tail -1 || true
sed 's/\(.*\) | \(.*\)/\1 | \1/' "$B/own_5.txt" > "$B/same.txt"; "$B/kern" small "$B/same.txt" 5 | tail -1 || true
echo "== exact, n = 3k+3"
for m in 4 5 6 7; do "$B/exact" "$B/own_$m.txt" $m 1 13 3; done
"$B/exact" "$B/own_7.txt" 7 1 1 4
"$B/exact" "$B/own_4.txt" 4 14 18 3; "$B/exact" "$B/own_5.txt" 5 14 18 3; "$B/exact" "$B/own_6.txt" 6 14 15 3
echo "== exact, n = 3k+2 (the claim need not hold)"
for m in 4 5 6 7; do "$B/exact" "$B/own_$m.txt" $m 1 8 2; done
