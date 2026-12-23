#!/bin/bash
# ladder.sh BIN SEEDFILE K_FROM K_TO M SECONDS R OUT [MAXSIZE]: grow counterexamples from k to k+1, keep the three lowest pairs
cp "$2" /tmp/ladder_$5_$7
for k in $(seq "$3" "$4"); do
  "$1" grow "$k" "$5" "$6" "$k" "$7" "${9:-99}" < /tmp/ladder_$5_$7 | grep ^low | sort -k2 -g > /tmp/ladder_out_$5_$7
  sed "s/^/k=$k M=$5 R=$7 /" /tmp/ladder_out_$5_$7 | head -2 >> "$8"
  head -3 /tmp/ladder_out_$5_$7 | sed 's/.*states [0-9]*  //' > /tmp/ladder_$5_$7
done
