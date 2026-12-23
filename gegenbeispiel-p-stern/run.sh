#!/bin/sh
# Rebuild and repeat; needs g++ with AVX-512 (vpopcntdq) and python3. Output goes to stdout.
#   ./run.sh small      controls and all pairs up to 11 leaves, about 10 s
#   ./run.sh all N [J]  all pairs with N leaves, from shape number J on (N = 12: 1 min; N = 13: about 45 min on 4 cores,
#                       stops after 25 min with "stopped before job J", then call it again with that J)
set -e
cd "$(dirname "$0")"
B=${TMPDIR:-/tmp}/pstern; mkdir -p "$B"
g++ -O3 -march=native -fopenmp exhaust.cpp -o "$B/exhaust" 2>/dev/null
one() { python3 shapes.py "$1" 3 > "$B/j$1"; python3 forms.py "$1" $2 > "$B/f$1$2"; tail -1 "$B/f$1$2"; "$B/exhaust" "$1" 3 "$B/f$1$2" "$B/j$1" "${3:-0}" 9999 1500; }
if [ "$1" = all ]; then one "$2" "" "${3:-0}"; exit; fi
for n in 8 9 10 11; do echo "== all pairs with $n leaves"; one $n > "$B/o$n"; grep -v FLAG "$B/o$n"; done
echo "== the only failures, recounted exactly"; python3 exact.py flags "$B/o8"
echo "== control: wrong range n + 2a >= 3k + 2"; for n in 9 10 11; do one $n 1 > "$B/c$n"; echo "n $n flagged $(grep -c FLAG "$B/c$n")"; done
python3 glue_exact.py selftest
