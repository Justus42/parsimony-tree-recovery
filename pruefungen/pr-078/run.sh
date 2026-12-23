#!/bin/bash
# Repeats everything in pr-078.md.  usage: ./run.sh PATH_TO_REPO_AT_THE_REVIEWED_COMMIT     about 2 minutes on 4 cores
# The path is only needed for the comparison with their list of pairs.  Needs g++ and numpy.
set -euo pipefail
cd "$(dirname "$0")"
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O3 -march=native plans.cpp -o "$B/plans"
g++ -O3 -march=native -fopenmp pstar.cpp -o "$B/pstar"
python3 tables.py 3 32 > "$B/t3.txt"
python3 tables.py 2 32 > "$B/t2.txt"
echo "== pairs of trees"
for m in 4 5 6 7 8 9; do "$B/plans" $m 2>&1 > "$B/plans$m.txt" | grep classes; done
echo "== all pairs, all sizes 1, 2, 3"
for m in 4 5 6 7 8 9; do "$B/pstar" "$B/t3.txt" "$B/plans$m.txt" 3 99 3 v; done
echo "== all sizes with n <= 11 (no reduction used; closes 9 <= n <= 11 for the excess)"
for m in 4 5 6 7 8 9; do "$B/pstar" "$B/t3.txt" "$B/plans$m.txt" 8 11 3 v; done
echo "== all sizes with n <= 18 (no reduction used)"
for m in 4 5 6 7 8; do "$B/pstar" "$B/t3.txt" "$B/plans$m.txt" 15 18 3; done
echo "== control: the range n + 2a >= 3k + 2 is too large"
for m in 4 5 6 7 8; do
    "$B/pstar" "$B/t2.txt" "$B/plans$m.txt" 3 99 2 dump $([ $m -ge 7 ] && echo $((m == 7 ? 40 : 4000)) || echo 1) > "$B/c$m.txt"
    head -1 "$B/c$m.txt"
    python3 check.py control "$B/plans$m.txt" "$B/c$m.txt" 2
done
for m in 7 8; do                                    # every rejected case, not only a sample
    "$B/pstar" "$B/t2.txt" "$B/plans$m.txt" 3 99 2 v > "$B/v$m.txt"
    python3 check.py control "$B/plans$m.txt" "$B/v$m.txt" 2
done
echo "== against the definitions"
python3 check.py exception
python3 check.py mean "$B"
step=(0 0 0 0 1 1 50 300 8000 120000)
for m in 4 5 6 7 8 9; do
    "$B/pstar" "$B/t3.txt" "$B/plans$m.txt" 6 $((m == 9 ? 14 : 18)) 3 dump ${step[$m]} > "$B/d$m.txt"
    python3 check.py brute "$B/plans$m.txt" "$B/d$m.txt" 60 16
done
awk 'NR % 700 == 1' "$B/plans9.txt" > "$B/p9.txt"
"$B/pstar" "$B/t3.txt" "$B/p9.txt" 3 99 3 dump 29000 > "$B/deep.txt"
python3 check.py control "$B/p9.txt" "$B/deep.txt" 3 150
if [ $# -ge 1 ]; then
    echo "== their list of pairs"
    for m in 4 5 6 7 8 9; do
        python3 "$1/sieben-bloecke/pairs.py" $m > "$B/theirs.txt"
        python3 check.py list "$B/plans$m.txt" "$B/theirs.txt"
    done
fi
