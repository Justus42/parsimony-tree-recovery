#!/bin/bash
# Repeats all searches except the complete runs for n = 11 and n = 12 (see BERICHT.md). About 10 minutes on 4 cores.
# Search results depend on the speed of the machine (time limits); the complete runs do not.
cd "$(dirname "$0")" || exit 1
B=${BUILD:-/tmp/jk}
mkdir -p "$B" ergebnisse
G="g++ -O3 -march=native -std=c++17"
for p in exh ann low blk pairs; do $G -o "$B/$p" $p.cpp || exit 1; done
$G -ffast-math -DPOINTS=48 -o "$B/many48" many.cpp
$G -ffast-math -DPOINTS=96 -o "$B/many96" many.cpp
export B
go() { xargs -P4 -L1 bash -c 'f=$0; shift 0; p=$1; shift; "$B/$p" "$@" > "ergebnisse/$f.txt"'; }
# control: number of violations outside the range, to be compared with ../jede-kirsche/ergebnisse/control_outside_range.txt
for n in 7 8; do for c in 3 2 1 0; do "$B/exh" $n $c 2 0 0 1 | grep pairs; done; done > ergebnisse/control.txt
for n in 9 10; do "$B/exh" $n 3 2 1 0 1; done > ergebnisse/exh_9_10.txt
python3 collect.py $(cd .. && ls -d */ | grep -vE "^(lean|literatur|jede-kirsche-gegensuche)/") > "$B/known.txt"
split -n r/4 "$B/known.txt" "$B/known_part_"
for q in a b c d; do "$B/pairs" < "$B/known_part_a$q" > "ergebnisse/known_$q.txt" & done
wait
go <<'L'
edge_n12_k3 ann J 12 3 20 7 3
edge_n15_k4 ann J 15 4 40 7 3
edge_n18_k5 ann J 18 5 60 7 3
edge_n21_k6 ann J 21 6 60 7 3
edge_n13_k8 ann J 13 8 20 1 3
edge_n14_k9 ann J 14 9 20 1 3
edge_n16_k9 ann J 16 9 40 1 3
edge_n17_k40 ann J 17 40 60 1 3
blocks_N32 blk J 14 40 3 0 7 7 7
blocks_N50 blk J 13 40 3 0 14 13 13
blocks_N102 blk J 13 40 3 0 30 29 33
blocks_N201 blk J 13 40 3 0 61 63 67
blocks_N311 blk J 13 40 5 0 101 100 100
many_N60 many48 J 10 40 2 60 0 1
many_N120 many96 J 10 40 4 120 0 1
many_check many96 J 5 30 3 100 0
interaction_r5 many48 J 5 50 4 60 2
interaction_r6 many48 J 6 50 13 60 2
interaction_r7 many48 J 7 50 11 60 2
low_n24_k2 low 24 2 20 1 0
low_n36_k2 low 36 2 30 1 0
low_n18_k3 low 18 3 30 1 0
low_n24_k3 low 24 3 40 1 0
leaf_n12 ann M 12 0 20 1 2
leaf_n14 ann M 14 0 30 1 2
leaf_n16 ann M 16 0 45 1 2
leaf_many many48 M 7 40 1 50 0
L
export NOCOMMON=1
go <<'L'
nocommon_n12 ann J 12 0 25 3
nocommon_n15 ann J 15 0 45 3
nocommon_n18 ann J 18 0 55 3
nocommon_leaf_n15 ann M 15 0 45 3
L
unset NOCOMMON
python3 check.py > ergebnisse/check.txt
