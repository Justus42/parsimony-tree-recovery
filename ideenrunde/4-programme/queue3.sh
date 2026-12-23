#!/bin/bash
cd "$(dirname "$0")"; R=ergebnisse
while pgrep -f queue2.sh >/dev/null; do sleep 1; done
par(){ for i in 0 1 2 3; do eval "$1" & done; wait; echo "$(date -u +%T) done: $1" >> $R/queue.log; }
par '/tmp/kstar 18 5 240 $((400+i)) > $R/kstar_18_5_$i.txt'
par '/tmp/kstar 21 6 420 $((400+i)) $((1+3*(i%2))) > $R/kstar_21_6_$i.txt'
echo "$(date -u +%T) ALL DONE 3" >> $R/queue.log
