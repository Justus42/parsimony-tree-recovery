#!/bin/bash
# Pairs on m blocks (default 8) with merge_fast.cpp on 4 cores.  usage: ./run_8.sh [m]     needs g++, python3, numpy
set -euo pipefail
cd "$(dirname "$0")"
m=${1:-8}
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O3 -march=native merge_fast.cpp -o "$B/fast"
python3 ../sieben-bloecke/pairs.py "$m" > "$B/pairs_$m.txt"
echo "m=$m: $(wc -l < "$B/pairs_$m.txt") pairs, sha256 $(sha256sum < "$B/pairs_$m.txt" | cut -c1-16)"
python3 weights.py 72 "$B/weights.bin"
cd "$B"
for i in 0 1 2 3; do ./fast weights.bin "pairs_$m.txt" $i 4 > "out_$i" & done
wait
cat out_*
