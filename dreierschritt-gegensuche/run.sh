#!/bin/bash
# builds everything and recounts all examples of BERICHT.md (needs AVX-512; python3 with numpy and python-flint)
set -e; cd "$(dirname "$0")"; B=${1:-/tmp/dreier}; mkdir -p "$B"
for p in drei comp jq one ratio per; do g++ -O3 -march=native -std=c++17 -o "$B/$p" $p.cpp & done; wait
echo "== three-leaf step, Fitch"; "$B/drei" 0 0 0 2 200 < beispiele/dreierschritt.txt
echo "== three-leaf step, Menger"; python3 menger.py 60 < beispiele/dreierschritt.txt
echo "== three-leaf step, 56 and 112 leaves"; for h in 3 4; do python3 exact.py $h $((h*h*20)) < beispiele/dreierschritt_block_56.txt; done
echo "== paid cherry step, caterpillar family"; "$B/jq" 0 0 0 0 61 < beispiele/raupenfamilie.txt; sed -n 4p beispiele/raupenfamilie.txt | python3 quartcheck.py cherry 200
echo "== quartet bound, coin weights"; "$B/jq" 0 0 0 0 61 < beispiele/vierer_paare.txt; python3 quartcheck.py pair 200 coin < beispiele/vierer_paare.txt
sed -n 2p beispiele/vierer_bloecke.txt | python3 quartcheck.py big 4 47; sed -n 1p beispiele/vierer_bloecke.txt | python3 quartcheck.py big 5 63; sed -n 2p beispiele/vierer_bloecke.txt | python3 quartcheck.py big 5 95; sed -n 3p beispiele/vierer_bloecke.txt | python3 quartcheck.py big 5 750
echo "== large trees, path packing"; python3 packing_big.py step 3 40 < beispiele/dreierschritt_block_56.txt; for q in "2 4" "1 5" "2 5"; do set -- $q; sed -n ${1}p beispiele/vierer_bloecke.txt | python3 packing_big.py ratio $2; done
