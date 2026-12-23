"""Control + idea 1 (orbit means) + idea 3 (joint table) + idea 4 (split of the level along an edge)."""
import sys, random
import numpy as np
from lib import *


def analyse(T, S, n, k):
    A, B = Tree(T, n), Tree(S, n)
    t, s = A.len, B.len
    lev = t == k
    D = int((s[lev] - k).sum())
    res = {'D': D}
    m = [A.orbit_mean(e, s) for e in range(len(A.edges))]
    assert all(abs(f[lev].sum() - s[lev].sum()) < 1e-6 for f in m)      # orbits stay inside the level
    assert all((A.orbit_mean(e, t) == t).all() for e in range(len(A.edges)))
    res['orbit'] = min(f[lev].min() for f in m) - k
    res['rootavg'] = sum(m)[lev].min() / len(m) - k
    N = np.zeros((n, n), int)
    np.add.at(N, (t, s), 1)
    # idea 3: N(k-d,k) <= N(k,k+d)
    res['diag'] = min(int(N[k, k + d] - N[k - d, k]) for d in range(1, k + 1))
    res['diagsym'] = min(int(N[k, k + d] + N[k + d, k] - N[k - d, k] - N[k, k - d]) for d in range(1, k + 1))
    res['sym'] = int(sum(d * (N[k, k + d] + N[k + d, k] - N[k - d, k] - N[k, k - d]) for d in range(1, k + 1)))
    # idea 4: fixed numbers of changes on both sides of an edge of T
    worst = 0
    for d, u in A.edges:
        c = A.cost[d]
        for j in range(k + 1):
            q = lev & (c == j)
            if q.any():
                worst = min(worst, (s[q] - k).mean())
    res['split'] = float(worst)
    return res


if __name__ == '__main__':
    # controls: level sizes equal for all trees, known loss at n = 8, k = 2
    rng = random.Random(1)
    a, b = Tree(random_tree(10, rng), 10), Tree(random_tree(10, rng), 10)
    assert (np.bincount(a.len) == np.bincount(b.len)).all()
    T8 = (((0, 1), (2, 3)), ((4, 5), 6)); S8 = (((0, 1), (4, 5)), ((2, 3), 6))
    print('control n=8 k=2', analyse(T8, S8, 8, 2)['D'])
    for n, k, cnt in ((9, 2, 60), (12, 3, 40), (15, 4, 8)):
        agg = {}
        bad = dict.fromkeys(['orbit', 'rootavg', 'diag', 'diagsym', 'sym', 'split'], 0)
        tot = 0
        for _ in range(cnt):
            T = random_tree(n, rng)
            p = list(range(n - 1)); rng.shuffle(p)
            c = [rng.choice(nnis(T)), random_tree(n, rng), relabel(T, p)]
            for S in c:
                if splits(S, n) == splits(T, n):
                    continue
                r = analyse(T, S, n, k); tot += 1
                assert r['D'] > 0
                for q in bad:
                    if r[q] < -1e-9:
                        bad[q] += 1
                    if q not in agg or r[q] < agg[q][0]:
                        agg[q] = (r[q], T, S)
        print(n, k, 'pairs', tot, 'violations', bad, {q: round(float(v[0]), 3) for q, v in agg.items()}, flush=True)
