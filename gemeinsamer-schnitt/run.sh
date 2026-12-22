#!/bin/bash
# All instances of W on m blocks.  usage: ./run.sh m [part parts]     4 cores; m = 8: 1 minute, m = 9: about 45 minutes (use parts 0 2, 1 2)
set -euo pipefail
cd "$(dirname "$0")"
m=$1; part=${2:-0}; parts=${3:-1}
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O3 -march=native merge_w.cpp -o "$B/merge_w"
python3 instances.py "$m" > "$B/instances_$m.txt"
echo "m=$m: $(wc -l < "$B/instances_$m.txt") instances, sha256 $(sha256sum < "$B/instances_$m.txt" | cut -c1-16)"
python3 tables.py 108 60 "$B/tables.bin"
cd "$B"
for i in 0 1 2 3; do ./merge_w tables.bin "instances_$m.txt" $((4 * part + i)) $((4 * parts)) > "out_$i" & done
wait
cat out_*
