"""far_driver.py EXE jobs seconds seed count M n   samples block patterns for far_search.

Shapes t: caterpillar, most balanced, and random ones on M blocks. Sizes: random small
blocks (1..4) with 1 to 3 large blocks taking the rest; k = (n-3)/3, the edge of the range.
The best NNI excess of T includes the edges inside the blocks, for block shapes chosen most
favourably for Q2 (exact integers, own_nni).
"""
import random
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from blocks import *

exe, jobs, seconds, seed, count, M, n = sys.argv[1], *map(int, sys.argv[2:])
rng = random.Random(seed)
k = (n - 3) // 3
A = (2 * n - 3 * k) * 2**k * comb(n - k - 1, k - 1) // k


def grow(kind):
    if kind == "caterpillar":
        t = 0
        for i in range(1, M):
            t = (t, i)
        return t
    if kind == "balanced":
        lv = list(range(M))
        while len(lv) > 2:
            lv = [tuple(lv[i:i + 2]) if len(lv[i:i + 2]) == 2 else lv[i] for i in range(0, len(lv), 2)]
        return tuple(lv)
    t = ((0, 1), 2)
    for i in range(3, M):
        a, b = rng.choice(list(edge_views(t)))
        t = ((a, i), b)
    return t


cases = []
while len(cases) < count:
    t = grow(["caterpillar", "balanced", "random", "random"][len(cases) % 4])
    big = rng.randint(1, 3)
    z = [rng.choice([1, 1, 2, 2, 2, 3, 4]) for _ in range(M - big)]
    rest = n - sum(z)
    if rest < big:
        z = [1 if rng.random() < .7 else 2 for _ in range(M - big)]
        rest = n - sum(z)
        if rest < big:
            continue
    cutp = sorted(rng.sample(range(1, rest), big - 1)) if big > 1 else []
    z += [b - a for a, b in zip([0] + cutp, cutp + [rest])]
    rng.shuffle(z)
    cases.append((z, t))


def run(job):
    i, (z, t) = job
    out = subprocess.run([exe, str(seconds), str(seed * 1000 + i)], text=True, capture_output=True, check=True,
                         input=f"{k} {','.join(map(str, z))} {str(t).replace(' ', '')}\n").stdout
    d = dict(x.split("=", 1) for x in out.split() if "=" in x)
    return float(d["far"]), min(float(d["nni"]), 1e300), int(d["descents"]), int(d["scored"]), out.strip()


with ThreadPoolExecutor(jobs) as pool:
    res = list(pool.map(run, enumerate(cases)))
own = [own_nni(t, z, k)[0] / A for z, t in cases]
ratio = [r[0] / o for r, o in zip(res, own)]
i = min(range(count), key=ratio.__getitem__)
print(f"M={M} n={n} k={k} (n=3k{n - 3 * k:+d}) patterns={count} descents={sum(r[2] for r in res)} trees_scored={sum(r[3] for r in res)} "
      f"non-adjacent tree at least as good as T: {sum(r[0] <= 1e-9 for r in res)}, better than best NNI: {sum(x < 1 - 1e-6 for x in ratio)}, "
      f"min_ratio={ratio[i]:.4f} [{res[i][4]}]", flush=True)
