#!/bin/bash
# The reviewed program merge_fast.cpp with two extra counters: smallest (value / sum of moduli) of an accepted row, and rows too close to call.
# Nothing else is changed.  usage: ./margin.sh DIR_OF_verschmelzen_AT_7fb7642 [m]      m = 8 takes about 10 min on 4 cores
set -euo pipefail
m=${2:-8}; R=$(cd "$1" && pwd); B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
python3 - "$R/merge_fast.cpp" "$B/margin.cpp" <<'P'
import sys
s = open(sys.argv[1]).read()
def put(a, b):
    global s
    assert s.count(a) == 1
    s = s.replace(a, b)
put("static long families = 0, mergers = 0;", "static long families = 0, mergers = 0, unclear = 0; static double margin = 1;")
put("    if (!(s > 1e-13 * a)) return false;", "    if (!(s > 1e-13 * a)) { if (s >= -1e-13 * a) unclear++; return false; }\n    if (s < margin * a) margin = s / a;")
put('%ld mergers\\n", av[2], first, step, good, total, families, mergers);', '%ld mergers, margin %.2e, %ld unclear\\n", av[2], first, step, good, total, families, mergers, margin, unclear);')
open(sys.argv[2], "w").write(s)
P
g++ -O3 -march=native "$B/margin.cpp" -o "$B/margin"
python3 "$R/weights.py" 72 "$B/weights.bin"; python3 "$R/../sieben-bloecke/pairs.py" $m > "$B/pairs_$m.txt"; cd "$B"
for i in 0 1 2 3; do ./margin weights.bin pairs_$m.txt $i 4 > out$i & done; wait; cat out?
