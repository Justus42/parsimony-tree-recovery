#!/bin/bash
# Runs all searches, four processes at a time. Binaries in /tmp, outputs in ergebnisse/.
cd "$(dirname "$0")"; R=ergebnisse
par(){ for i in 0 1 2 3; do eval "$1" & done; wait; echo "$(date -u +%T) done: $1" >> $R/queue.log; }
for x in "20 6" "21 6" "24 7"; do set -- $x; python3 families.py $1 $2 2>/dev/null | sort -k4,4 > /tmp/fam$1; done
par '/tmp/famrun /tmp/fam20 $i 4 > $R/fam_20_$i.txt'
par '/tmp/famrun /tmp/fam21 $i 4 > $R/fam_21_$i.txt'
par 'DUMP=/tmp/v20_$i.txt /tmp/anneal2 20 6 120 $((100+i)) r > $R/anneal_20_6_r_$i.txt'
par 'DUMP=/tmp/v23_$i.txt /tmp/anneal2 23 7 300 $((100+i)) r > $R/anneal_23_7_r_$i.txt'
par '/tmp/anneal2 18 5 300 $((200+i)) $(echo qqrm|cut -c$((i+1))) > $R/anneal_18_5_$i.txt'
par '/tmp/anneal2 21 6 500 $((200+i)) $(echo qqrm|cut -c$((i+1))) > $R/anneal_21_6_$i.txt'
par '/tmp/anneal2 24 7 1200 $((200+i)) $(echo qqqr|cut -c$((i+1))) > $R/anneal_24_7_$i.txt'
par '/tmp/cross 18 5 $i 4 300 7 > $R/cross_18_5_$i.txt'
par '/tmp/cross 21 6 $i 4 500 7 > $R/cross_21_6_$i.txt'
par '/tmp/cross 24 7 $i 4 700 7 > $R/cross_24_7_$i.txt'
par '/tmp/extend 21 6 /tmp/v20_$i.txt 500 1 > $R/extend_21_6_$i.txt'
par '/tmp/extend 24 7 /tmp/v23_$i.txt 80 1 > $R/extend_24_7_$i.txt'
par '/tmp/flood2 21 6 300 $i 4 0 3 500 > $R/flood_21_6_$i.txt'
par '/tmp/famrun /tmp/fam24 $i 4 > $R/fam_24_$i.txt'
par '/tmp/flood2 24 7 0 $i 4 400 3 700 > $R/flood_24_7_$i.txt'
echo "$(date -u +%T) ALL DONE" >> $R/queue.log
