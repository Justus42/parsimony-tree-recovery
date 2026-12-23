#!/bin/bash
# about 6 minutes on 4 cores, needs g++ and a CPU with AVX-512 VPOPCNTDQ for brute.cpp only
set -e
cd "$(dirname "$0")"; B=/tmp/rg; O=ergebnisse; mkdir -p $B $O
for p in nni pairs two full; do g++ -O3 -march=native -ffast-math -std=c++17 -o $B/$p $p.cpp; done
g++ -O3 -march=native -std=c++17 -pthread -Wno-ignored-attributes -o $B/brute brute.cpp
T15="(0, (((((((2, 10), 8), 1), ((3, 4), 12)), 9), ((6, (13, 11)), (7, 14))), 5))"
S15="(0, ((((((2, 10), (8, 1)), ((3, 4), 12)), 9), (((13, 11), 6), (7, 14))), 5))"
T33="(0, (1, ((((2, 3), ((4, 5), (6, 7))), (((8, 9), (10, 11)), ((12, 13), (14, 15)))), ((16, 17), (((18, 19), ((20, 21), (22, (23, 24)))), (((25, 26), (27, 28)), ((29, 30), (31, 32))))))))"
S33="(0, (1, ((16, 17), ((((2, 3), ((4, 5), (6, 7))), (((8, 9), (10, 11)), ((12, 13), (14, 15)))), (((18, 19), ((20, 21), (22, (23, 24)))), (((25, 26), (27, 28)), ((29, 30), (31, 32))))))))"
T30="(0, (1, ((((2, 3), ((4, 5), (6, 7))), ((8, 9), ((10, 11), (12, 13)))), ((14, 15), (((16, 17), ((18, 19), (20, 21))), (((22, 23), (24, 25)), ((26, 27), (28, 29))))))))"
S30="(0, (1, ((14, 15), ((((2, 3), ((4, 5), (6, 7))), ((8, 9), ((10, 11), (12, 13)))), (((16, 17), ((18, 19), (20, 21))), (((22, 23), (24, 25)), ((26, 27), (28, 29))))))))"
{ $B/brute 15 1 "$T15" "$S15"; $B/brute 33 10 "$T33" "$S33"; } > $O/brute.txt
python3 exact.py 200 > $O/exact.txt
python3 exact.py big > $O/exact_big.txt &
python3 large.py > $O/large.txt
python3 weaker.py > $O/weaker.txt
{ $B/nni 9 2 0 1; $B/nni 12 3 0 1; $B/nni 15 4 0 1; $B/nni 15 1 0 1; $B/nni 18 5 0 1; $B/nni 19 5 0 1; $B/nni 21 6 0 1; } > $O/nni_all.txt
{ for q in 0 1 2; do for p in $(seq $q 3 23); do $B/nni 24 7 $p 24 16; done & done; wait; } | sort > $O/nni_24_7.txt
{ $B/nni 27 8 0 1 13 2 & $B/nni 30 9 0 1 14 2 & $B/nni 33 10 29 40 15 2 & wait; } | sort > $O/nni_cherries.txt
{ for s in 1 2 3; do $B/full 18 5 50 $s - .1 & done; wait; $B/full 9 2 5 1 - .1; $B/full 15 1 20 1 - .1; } > $O/full.txt
{ $B/pairs 24 2 40 1 - - .02 & $B/pairs 24 7 40 1 - - .05 & $B/pairs 30 9 40 1 - - .05 & $B/pairs 30 9 40 1 "$T30" "$S30" .00001 raw & wait; } > $O/pairs.txt
{ for p in 0 1 2 3; do $B/two 30 9 "$T30" $p 8 & done; wait; } > $O/two.txt
wait
