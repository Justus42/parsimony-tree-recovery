#!/bin/bash
# Second part (first part: queue.sh up to the n=21 annealing, stopped by hand because plain annealing was too weak at n=23).
cd "$(dirname "$0")"; R=ergebnisse
while pgrep -x anneal2 >/dev/null; do sleep 1; done
par(){ for i in 0 1 2 3; do eval "$1" & done; wait; echo "$(date -u +%T) done: $1" >> $R/queue.log; }
par 'DUMP=/tmp/v23_$i.txt /tmp/anneal3 23 7 300 $((300+i)) q $(echo 16 32 16 32|cut -d" " -f$((i+1))) $(echo 4000 8000 8000 16000|cut -d" " -f$((i+1))) > $R/anneal3_23_7_$i.txt'
par '/tmp/anneal3 24 7 1200 $((300+i)) q $(echo 16 32 16 32|cut -d" " -f$((i+1))) $(echo 4000 8000 8000 16000|cut -d" " -f$((i+1))) > $R/anneal3_24_7_$i.txt'
par '/tmp/cross 18 5 $i 4 300 7 > $R/cross_18_5_$i.txt'
par '/tmp/cross 21 6 $i 4 500 7 > $R/cross_21_6_$i.txt'
par '/tmp/cross 24 7 $i 4 700 7 > $R/cross_24_7_$i.txt'
par '/tmp/extend 21 6 /tmp/v20_$i.txt 500 1 > $R/extend_21_6_$i.txt'
par '/tmp/extend 24 7 /tmp/v23_$i.txt 80 1 > $R/extend_24_7_$i.txt'
par '/tmp/flood2 21 6 300 $i 4 0 3 500 > $R/flood_21_6_$i.txt'
par '/tmp/famrun /tmp/fam24 $i 4 > $R/fam_24_$i.txt'
par '/tmp/flood2 24 7 0 $i 4 400 3 700 > $R/flood_24_7_$i.txt'
echo "$(date -u +%T) ALL DONE" >> $R/queue.log
