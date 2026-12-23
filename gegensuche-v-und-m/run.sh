#!/bin/bash
# searches of the report, about six minutes on four cores (AVX-512 with vpopcntdq); n = 11 of allm takes 4 x 10 min more
cd "$(dirname "$0")"; O=${TMPDIR:-/tmp}/vm; mkdir -p "$O"
G="g++ -O3 -march=native -std=c++17 -Wno-ignored-attributes -I../kirsche-gegensuche"
$G -o "$O/vs" vs.cpp & $G -o "$O/allm" allm.cpp & for p in vlow vex vmc; do $G -DMAX_LEAVES=60 -o "$O/$p" $p.cpp & done; $G -o "$O/rnd" rnd.cpp & $G -o "$O/dense" dense.cpp & wait
par() { local i=0 f; for f in "$@"; do bash -c "$f" > "$O/part$i" & i=$((i+1)); done; wait; for ((f=0; f<i; f++)); do cat "$O/part$f"; done; }
{ par "$O/vlow 17 40 1 40000" "$O/vlow 18 40 1 40000" "$O/vlow 19 40 1 40000" "$O/vlow 20 40 7 60000"
  par "$O/vs 11 25 1 10000 -1 1 47" "$O/vs 13 25 1 8000 -1 1 47" "$O/vs 15 25 1 6000 -1 1 47" "$O/vs 18 40 3 3000 -1 1 4"
  echo "exponent n^2/2"; par "$O/vs 13 30 11 6000 84 0 47" "$O/vs 16 30 12 5000 128 0 47" "$O/vs 18 30 13 3000 162 0 47" "$O/vs 21 30 14 1500 220 1 47"; } > ergebnisse/suche_v.txt
{ par "$O/vex 12 25 1 20000 0" "$O/vex 14 25 1 20000 0" "$O/vex 16 25 1 20000 0" "$O/vex 18 25 1 20000 1"
  par "$O/vex 20 25 3 20000 1" "$O/vex 24 25 1 20000 1" "$O/vex 36 25 1 20000 1" "$O/vex 54 40 3 30000 1"; } > ergebnisse/suche_m.txt
{ par "$O/vmc 12 40 3 4000 9 0" "$O/vmc 14 40 3 4000 11 0" "$O/vmc 18 40 3 4000 15 0" "$O/vmc 24 40 3 4000 21 0"
  par "$O/vmc 32 45 4 3000 29 0" "$O/vmc 45 45 4 3000 42 0" "$O/vmc 24 45 4 3000 15 0" "$O/vmc 24 45 4 3000 8 0"; } > ergebnisse/ohne_gemeinsame_kante.txt
for k in 0 1 2 3 4; do echo "20 $k 40000000"; echo "60 $k 20000000"; echo "200 $k 12000000"; echo "1000 $k 3000000"; done | xargs -P 4 -L 1 sh -c '"'"$O"'/rnd" $0 $2 $1 1' | sort -k3,3n -k1,1V > ergebnisse/zufall.txt
par "$O/dense 60 60 60 11 14" "$O/dense 30 120 60 12 14" "$O/dense 40 60 60 14 3" "$O/dense 16 200 60 13 14" > ergebnisse/dicht.txt
python3 dense_exact.py 13 > ergebnisse/dicht_exakt.txt
