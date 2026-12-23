#!/bin/sh
# Exact confirmation of every violation in the report, each with both programs.  About 5 minutes (n=972 with program 1 alone about 5 more; skip with "kurz").
g++ -O3 -march=native second.cpp -o /tmp/second || exit 1
A="(((((((((((6,1),3),8),10),0),9),7),11),4),5),2)"; B="((9,((3,11),(2,((7,6),10)))),((8,4),((5,0),1)))"
C="(7,(((((11,(9,(10,(1,4)))),8),6),((0,5),2)),3))"; D="(((2,4),8),((0,((10,6),((7,(5,11)),1))),(9,3)))"
E=0,1,2,3,4,5,6,7; F=1,7,2,5,3,0,4,6
for p in "" second; do
  python3 verify.py "$A" "$B" 19 ergebnisse/schnitt-12er-228.txt $p
  python3 verify.py "$C" "$D" 20 ergebnisse/schnitt-12er-240.txt $p
  python3 verify.py $E $F 24 simple $p
  python3 verify.py $E $F 54 ergebnisse/schnitt-dot-432.txt $p
  python3 verify.py $E $F 72 simple $p
  python3 verify.py "$C" "$D" 41 ergebnisse/schnitt-12er-492-drei-blaetter.txt radius=3 $p
  [ "$1" = kurz ] || python3 verify.py "$C" "$D" 81 ergebnisse/schnitt-12er-972-vier-blaetter.txt radius=4 $p
done
