#!/bin/sh
# usage: hunt.sh BINARY OUTDIR   random T, annealed S, then joint local search over (sizes, T, S). About 15 minutes.
export PYTHONHASHSEED=0
one() {  # blocks K count seconds seed
  python3 sample.py $2 $3 $4 $6 > /tmp/hunt.in
  for i in 0 1 2 3; do awk "NR%4==$i" /tmp/hunt.in | $1 $5 $6$i > /tmp/hunt.$i & done; wait
  cat /tmp/hunt.[0-3] | grep '^gain' | sort -t= -k2 -g | sed 's/.* S=\([^ ]*\) | \(.*\)/\2 \1/' | head -12 | python3 improve.py $1 100 | grep BEST | sort -k2 -g
}
B=$1
for c in "9 5 40 3" "10 5 32 4" "9 inf:0 40 3" "10 inf:0 32 4" "11 6 24 8" "11 inf:0 20 10" "12 7 12 20"; do
  set -- $c; one $B $1 $2 $3 $4 7 > ergebnisse/hunt_m$1_k$(echo $2 | tr -d :).txt
done
