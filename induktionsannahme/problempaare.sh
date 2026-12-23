#!/bin/sh
# JQ, J* and the parts E, L on the problem pairs of PR 165 (frage-neu/pairs.txt) and PR 168 (dreierschritt-gegensuche/beispiele).
# Both orders (T,S) and (S,T) of every pair.  Needs /tmp/zust (g++ -O3 -march=native -std=c++17 -pthread -o /tmp/zust zust.cpp).
cd "$(dirname "$0")"
for f in ../frage-neu/pairs.txt ../dreierschritt-gegensuche/beispiele/dreierschritt.txt ../dreierschritt-gegensuche/beispiele/raupenfamilie.txt \
         ../dreierschritt-gegensuche/beispiele/vierer_paare.txt; do
  for n in $(awk '{print gsub(/,/,",",$1)+1}' "$f" | sort -n | uniq); do
    [ "$n" -gt 22 ] && continue
    /tmp/zust file "$n" "/tmp/pp$n.bin" < "$f" 2>/dev/null
    echo "== $f n=$n"
    python3 paare.py "/tmp/pp$n.bin"
  done
done
