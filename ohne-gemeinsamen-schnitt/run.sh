#!/bin/sh
# all searches quoted in BERICHT.md, about 10 minutes on 4 cores
set -e
cd "$(dirname "$0")"
g++ -O3 -march=native -fopenmp -std=c++17 search.cpp -o /tmp/search
g++ -O3 -march=native -std=c++17 caterpillar.cpp -o /tmp/caterpillar
/tmp/search 9 2 5 E 1 A; /tmp/search 12 3 8 E 1 A; /tmp/search 15 4 15 E 1 A
/tmp/search 15 4 8 E 1 A far; /tmp/search 18 5 30 E 1 A far
for a in "8 2" "11 3" "14 4" "10 3" "13 4"; do /tmp/search $a 8 E 3 A; done
for a in "9 2 5" "10 2 5" "12 3 10" "13 3 10" "15 4 15" "16 4 20" "18 5 40" "21 6 90"; do /tmp/search $a X 1 A; done
for a in "9 2 5" "12 3 10" "15 4 20" "18 5 40"; do /tmp/search $a E 5 B; /tmp/search $a X 5 B; done
for a in "9 2 5" "12 3 15" "15 4 30"; do /tmp/search $a rule 1 A; done
/tmp/caterpillar 31 1 30 1
