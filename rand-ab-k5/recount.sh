#!/bin/sh
# independent recount (verify.py, Sankoff on all 2^n characters) of the best pairs of boundary for n <= 21
grep -E '^n=(17|18|21) ' ergebnisse/anneal_boundary.txt | while read -r l; do
  k=$(echo "$l" | sed 's/.* k=\([0-9]*\) .*/\1/'); t=$(echo "$l" | sed 's/.* T=\([^ ]*\).*/\1/'); s=$(echo "$l" | sed 's/.* S=//')
  echo "$l" | sed 's/ runs.*best:/ boundary:/; s/ T=.*//'; echo "   |A_k|, excess: $(python3 verify.py "$k" "$t" "$s")"
done
