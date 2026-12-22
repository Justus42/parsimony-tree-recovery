#!/bin/bash
# Everything behind pruefungen/pr-066.md.  usage: ./run.sh DIR_OF_verschmelzen_AT_7fb7642      needs g++ (OpenMP), python3, numpy (for the list under review)
# About 10 min on 4 cores.  The rerun of the reviewed program with its margin is in margin.sh.
set -euo pipefail
export LC_ALL=C
R=$(cd "$1" && pwd); cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O3 -march=native -fopenmp batch.cpp -o "$B/batch"; g++ -O3 -march=native -fopenmp direct.cpp -o "$B/direct"
echo "== lists of pairs"
for m in 4 5 6 7 8; do python3 "$R/../sieben-bloecke/pairs.py" $m > "$B/rev_$m.txt"; python3 pairs.py $m "$B/own_$m.txt" "$B/rev_$m.txt"; done
echo "== weights"
python3 weights.py 90 48 "$B/w.bin"; python3 "$R/weights.py" 72 "$B/rw.bin"; python3 compare_weights.py "$B/w.bin" "$B/rw.bin"
echo "== the induction, n >= 3k+3"
for m in 4 5 6; do "$B/batch" "$B/w.bin" "$B/own_$m.txt" $m 3 1; done                   # with the check that names determine functions
"$B/batch" "$B/w.bin" "$B/own_7.txt" 7; "$B/batch" "$B/w.bin" "$B/own_8.txt" 8 3 0 "$B/sample.txt"
echo "== sample of one-variable claims, integers only"; python3 check_sample.py "$B/sample.txt" 0 1
echo "== controls: S = T, and n >= 3k+2; the claim must fail where direct counting finds a violation"
head -3 "$B/own_6.txt" | sed 's/\(.*\) | \(.*\)/\1 | \1/' > "$B/same.txt"; "$B/batch" "$B/w.bin" "$B/same.txt" 6
for m in 4 5 6 7; do "$B/batch" "$B/w.bin" "$B/own_$m.txt" $m 2; done
python3 control_6_blocks.py "$B/own_6.txt"
echo "== direct counting of all characters"
for a in "4 2 8" "5 3 11" "5 4 14" "6 4 14" "7 4 14" "8 4 14" "4 2 9" "5 2 9" "6 2 9" "7 2 9" "8 1 8" "8 1 9" "8 2 9" "8 2 10" "8 3 12" "8 4 15"; do "$B/direct" "$B/own_${a:0:1}.txt" $a; done
echo "== spot checks for large k"; for s in 1 2 3 4; do python3 large_k.py "$B/own_8.txt" 8 25 $s & done; wait
