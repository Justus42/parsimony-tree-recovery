#!/bin/bash
# Random search for violations of P+ (floating point, a hint only).  usage: ./search.sh nmax offset seed   offset 1 = control (false range n >= 3k + 2)
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
sed 's/if(!(v>1e-12\*u))ok=false/if(!(v>=-1e-11*u))ok=false/' ../kleine-bloecke/search.cpp > "$B/s.cpp"      # >= instead of >
grep -q 'v>=-1e-11' "$B/s.cpp"
g++ -O3 -march=native -fopenmp "$B/s.cpp" -o "$B/s"
python3 -B p_plus_rows.py 2 $(($1 + 1)) "$B/rows"
"$B/s" "$1" 900 "$3" 4000 5 "$B/rows" "$2" | cut -c1-110
