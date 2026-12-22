"""bnb and plain enumeration must report the same numbers of better and equal trees.

usage: check_bnb_against_enumeration.py BNB   (reads ergebnisse/all_trees_small.txt)
"""
import re
import subprocess
import sys
from pathlib import Path
from trees import all_shapes

rows = (Path(__file__).parent / "ergebnisse/all_trees_small.txt").read_text().splitlines()[1:]
rows = [tuple(map(int, r.split()[:6])) for r in rows]
inp = "".join(f"{k} {all_shapes(n)[i]}\n".replace(", ", ",") for n, k, i, *_ in rows)
out = subprocess.run([sys.argv[1]], input=inp, text=True, capture_output=True, check=True).stdout.splitlines()
assert len(out) == len(rows)
for (n, k, i, _, better, equal), line in zip(rows, out):
    got = tuple(int(x) for x in re.search(r"better=(\d+) equal=(\d+) complete", line).groups())
    assert got == (better, equal), (n, k, i, got, better, equal)
print(f"bnb = enumeration for all {len(rows)} (shape, k) cases with n = 6..9, "
      f"{sum(r[4] + r[5] > 0 for r in rows)} of them with better or equal trees")
