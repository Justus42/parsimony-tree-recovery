#!/bin/bash
# P* for all pairs on m blocks with sizes 1, 2, 3, integers only, 4 cores.  usage: ./run.sh m     m = 8: seconds, m = 9: about 3 minutes
set -euo pipefail
cd "$(dirname "$0")"
m=$1
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O3 -march=native small_blocks.cpp -o "$B/small_blocks"
python3 rows.py "$m" $((3 * m)) "$B/rows.bin" exact
python3 ../sieben-bloecke/pairs.py "$m" > "$B/pairs_$m.txt"
echo "m=$m: $(wc -l < "$B/pairs_$m.txt") pairs, sha256 $(sha256sum < "$B/pairs_$m.txt" | cut -c1-16)"
cd "$B"
for i in 0 1 2 3; do ./small_blocks rows.bin "pairs_$m.txt" $i 4 > "out_$i" & done
wait
cat out_*
