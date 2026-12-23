#!/bin/sh
# All runs behind BERICHT.md; about 15 minutes on 4 cores.  Search results depend on the running time.
set -e
cd "$(dirname "$0")"
B=$(mktemp -d)
g++ -std=c++17 -O3 -march=native -o "$B/pairs" all_pairs.cpp
g++ -std=c++17 -O3 -march=native -o "$B/clades" clade_search.cpp
python3 check.py large > ergebnisse/check.txt
for a in "6 1" "7 1" "7 2" "8 1" "8 2" "9 1" "9 2"; do "$B/pairs" $a; done > ergebnisse/all_pairs.txt
# control runs first: "any tau", and n = 3k + 1, where violations exist
printf '%s\n' "9 2 8 20 1 0" "10 3 10 20 1 1" "13 4 13 40 1 1" \
  "12 1 11 60 1 1" "15 2 14 60 1 1" "15 3 14 60 1 1" \
  "12 3 12 60 1 1" "12 3 11 90 1 1" "12 3 10 90 1 1" "12 3 8 90 1 1" "12 3 5 60 1 1" \
  "15 4 15 90 1 1" "15 4 14 150 1 1" "15 4 13 150 1 1" "15 4 11 150 1 1" "15 4 8 90 1 1" \
  "18 5 18 150 1 1" "18 5 17 200 1 1" "18 5 16 200 1 1" "18 5 13 150 1 1" "18 5 9 150 1 1" \
  "21 6 21 95 1 1" "21 6 20 95 1 1" "21 6 18 95 1 1" "21 6 11 95 1 1" |
  xargs -P 4 -I{} sh -c "\"$B/clades\" {} > \"$B/\$(echo {} | tr ' ' _).txt\""
for f in $(ls "$B"/*.txt | sort -V); do cat "$f"; done > ergebnisse/clade_search.txt
rm -r "$B"
