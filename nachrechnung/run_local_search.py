"""run_local_search.py EXE n k shapes seconds seed

Takes the given number of shapes T (0 = all): half those with the smallest
excess among NNI neighbours, half at random. Reports the best tree != T found
and compares it with the best NNI neighbour.
"""
import random
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from formula import predicted
from trees import all_shapes, edges, leaves

exe = sys.argv[1]
n, k, want, seconds, seed = map(int, sys.argv[2:7])


def nni_gap(t):
    return min(predicted([len(leaves(s)) for s in (*x, *y)], k) for x, y in edges(t)
               if not isinstance(x, int) and not isinstance(y, int))


shapes = sorted(((nni_gap(t), t) for t in all_shapes(n)), key=lambda p: p[0])
total = len(shapes)
if 0 < want < total:
    rest = shapes[want // 2:]
    random.Random(seed).shuffle(rest)
    shapes = shapes[: want // 2] + rest[: want - want // 2]


def one(job):
    i, (gap, t) = job
    out = subprocess.run([exe, str(seconds), str(seed + i)], input=f"{k} {t}".replace(", ", ","),
                         text=True, capture_output=True, check=True).stdout
    return gap, int(re.search(r"min_excess=(-?\d+)", out)[1]), int(re.search(r"scored=(\d+)", out)[1]), \
        int(re.search(r"descents=(\d+)", out)[1]), out


start = time.time()
with ThreadPoolExecutor(4) as pool:
    res = list(pool.map(one, enumerate(shapes)))
print(f"n={n} k={k} in_range={'yes' if 3 * k <= n - 3 else 'no'} shapes={len(res)}/{total} seed={seed} "
      f"trees_scored={sum(r[2] for r in res)} descents={sum(r[3] for r in res)} "
      f"shapes_with_T'_at_least_as_good={sum(r[1] <= 0 for r in res)} smallest_excess={min(r[1] for r in res)} "
      f"best_found_vs_best_NNI: better={sum(r[1] < r[0] for r in res)} same={sum(r[1] == r[0] for r in res)} "
      f"worse={sum(r[1] > r[0] for r in res)} wall={time.time() - start:.0f}s", flush=True)
for r in res:
    if r[1] <= 0:
        print("   ", r[4].strip()[:400])
