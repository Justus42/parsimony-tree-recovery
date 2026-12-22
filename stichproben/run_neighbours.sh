#!/bin/sh
# Grid for simulate_neighbours.cpp, about one minute on 4 cores. Usage: ./run_neighbours.sh /tmp/nni > ergebnisse/nachbarn.txt
for s in cat bal rnd; do
  for q in "50 1" "50 5" "50 10" "50 15" "100 1" "100 3" "100 10" "100 20" "100 32" "200 2" "200 6" "200 20" "200 40" "200 65" \
           "400 4" "400 12" "400 40" "400 80" "400 132" "800 80" "800 160" "800 265"; do echo "$s $q 100 7"; done
done | xargs -P 4 -L 1 "$1" | sort -V
