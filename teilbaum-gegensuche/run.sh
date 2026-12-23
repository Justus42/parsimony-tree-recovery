#!/bin/bash
# about 10 minutes on 4 cores
cd "$(dirname "$0")"; B=/tmp/tg; O=ergebnisse; mkdir -p $B $O
for p in nni blocks big_blocks; do g++ -O3 -march=native -ffast-math -std=c++17 -o $B/$p $p.cpp; done
python3 exact.py > $O/exact.txt
python3 walking.py > $O/walking.txt &
for x in "9 2 0" "10 3 1" "11 3 1" "12 3 0" "13 4 1" "14 4 1" "15 4 0" "15 6 3" "16 4 0" "16 5 1" "17 5 1" "18 5 0" "21 6 0"; do echo $x; done | xargs -P3 -L1 sh -c "$B/nni \$0 \$1 \$2 0 1" | sort > $O/nni_all.txt
for x in "24 7 0 12 1" "30 9 0 12 1" "45 14 0 12 1" "60 19 0 12 1" "60 19 0 12 1 1" "60 19 0 12 1 3" "60 19 0 12 1 10" "150 49 0 15 1" "150 49 0 15 1 1" "150 49 0 15 1 10" "600 199 0 25 1" "60 3 0 12 1" "60 12 0 12 1"; do echo $x; done | xargs -P4 -L1 $B/nni | sort > $O/nni_search.txt
wait
par() { "$@" & while [ $(jobs -r | wc -l) -ge 4 ]; do sleep 0.3; done; }
{ for n in 10 11 12 13 14; do ONE=1 par $B/blocks 7 25 1 1 $n $n; done; ONE=1 par $B/blocks 8 25 1 1 16 16; ONE=1 par $B/blocks 8 25 1 1 17 17; ONE=1 par $B/blocks 8 25 1 0 15 15
  for s in 1 2; do ONE=1 par $B/blocks 9 60 $s 0 18 18; par $B/blocks 9 60 $s 0 18 18; ONE=1 par $B/blocks 9 60 $s 0 21 21; done; ONE=1 par $B/blocks 10 60 1 0 18 18; ONE=1 par $B/blocks 9 60 1 0 24 45; wait; } | sort -t= -k5 > $O/blocks.txt
{ export CH=1; par $B/big_blocks 7 45 1 0 2000 5 40; par $B/big_blocks 7 45 2 0 2000 3 18; par $B/big_blocks 7 45 3 0 2000 9 18; par $B/big_blocks 8 45 4 0 2000 5 60; unset CH; par $B/big_blocks 6 45 1 0 1000 1 18; for s in -1 -2; do par $B/big_blocks 6 10 1 $s 4; done; wait; } > $O/big_blocks.txt
echo done
