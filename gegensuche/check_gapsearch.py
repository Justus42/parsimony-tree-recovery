"""check_gapsearch.py EXE   gapsearch against full enumeration of all trees, n = 7, 8, 9,
for all shapes and k, with several widened limits and several sizes D of the fixed leaf set."""
import subprocess
import sys
import numpy as np
from blocks import *

exe = sys.argv[1]
cases = found = control = 0
for n in (7, 8, 9):
    s = np.array(states(n))
    s = s[:, (s != 3).all(axis=0)]                       # all characters up to complement
    trees = all_trees(n)
    L = np.array([change_counts(t, s) for t in trees], np.int64)
    index = {splits(t): i for i, t in enumerate(trees)}
    for t in shapes(n):
        me = index[splits(t)]
        for k in range(1, L[me].max() + 1):
            e = 2 * (L[:, L[me] == k].sum(axis=1) - L[me][L[me] == k].sum())
            nn = [i for i, u in enumerate(trees) if len(splits(u) - splits(t)) == 1]
            best = e[nn].min()
            for D, extra in ((4, 0), (6, 20), (7, 60)):
                out = subprocess.run([exe, str(D), str(extra)], input=f"{k} {str(t).replace(' ', '')}\n",
                                     text=True, capture_output=True, check=True).stdout
                d = dict(x.split("=", 1) for x in out.split() if "=" in x)
                limit = max(best, 0) + extra
                want = [best, (e < 0).sum(), (e == 0).sum() - 1, (e < best).sum() - (best > 0), (e <= limit).sum() - 1]
                got = [int(d[x]) for x in ("best_NNI_excess", "better_than_T", "tie_with_T", "better_than_NNI", "trees_within_limit")]
                assert want == got, (n, k, t, D, extra, want, got)
                cases += 1
                found += got[4]
                control += got[3] > 0
print(f"gapsearch = full enumeration in {cases} runs, {found} trees listed in total, "
      f"{control} runs with a tree better than all NNI neighbours (positive control for question 2)")
