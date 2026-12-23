#!/bin/bash
# all searches of the report, about four minutes on four cores (AVX-512 with vpopcntdq)
cd "$(dirname "$0")"; O=${TMPDIR:-/tmp}/umf; mkdir -p "$O"
G="g++ -O3 -march=native -std=c++17 -Wno-ignored-attributes -DMAX_LEAVES=40 -I../kirsche-gegensuche"
for p in control worst rest low_rest all_rest; do $G -o "$O/$p" $p.cpp & done; wait
par() { local i=0 f; for f in "$@"; do bash -c "$f" > "$O/part$i" & i=$((i+1)); done; wait; for ((f=0; f<i; f++)); do cat "$O/part$f"; done; }
"$O/control" > ergebnisse/control.txt
{ echo "largest sum W / lead, 2 <= k <= (n-3)/3"; par "$O/worst 9 25 1 0 3000" "$O/worst 12 25 1 0 3000" "$O/worst 15 25 1 0 3000" "$O/worst 18 25 3 0 1500 5"
  echo "the same without a common edge"; export APART=1; par "$O/worst 9 25 4 0 3000 2" "$O/worst 12 25 4 0 3000 3" "$O/worst 15 25 4 0 3000 4" "$O/worst 18 25 4 0 3000 5"; } > ergebnisse/worst.txt
unset APART
{ echo "smallest mean of Br_j / F_j over the suitable ends, orders 2-36; last number = common cherries"
  par "$O/rest 11 25 1 20000 2 36 0 0" "$O/rest 13 25 6 8000 2 36 0 4" "$O/rest 14 25 2 6000 2 36 0 5" "$O/rest 15 25 5 6000 2 36 0 6"
  par "$O/rest 16 25 2 6000 2 36 0 6" "$O/rest 17 25 24 5000 2 36 0 8" "$O/rest 18 25 2 6000 2 36 0 7" "$O/rest 11 25 5 20000 2 36 2 0"
  echo "(the last line is the smallest single end)"
  echo "without a common edge"; export APART=1; par "$O/rest 10 25 4 10000 2 36 0" "$O/rest 12 25 4 10000 2 36 0" "$O/rest 14 25 4 10000 2 36 0" "$O/rest 16 25 4 10000 2 36 0"; unset APART
  echo "order 1"; par "$O/rest 10 25 3 15000 1 1 0" "$O/rest 14 25 3 15000 1 1 0" "$O/low_rest 18 25 1 30000 1 0" "$O/low_rest 26 25 3 30000 1 0"
  echo "order 2, large n"; par "$O/low_rest 17 25 4 4000 2 8" "$O/low_rest 18 25 2 6000 2 7" "$O/low_rest 20 25 5 4000 2 9" "$O/low_rest 22 25 2 6000 2 9"; } > ergebnisse/rest.txt
{ "$O/all_rest" 9 0 1; par "$O/all_rest 10 0 4" "$O/all_rest 10 1 4" "$O/all_rest 10 2 4" "$O/all_rest 10 3 4"; } > ergebnisse/all_rest.txt
./extend.sh "$O/low_rest" > ergebnisse/extend.txt
