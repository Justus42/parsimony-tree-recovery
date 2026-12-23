"""Idea: weighted parsimony landscape. For fixed T, L(S) = sum_x phi(t(x)) s(x) over all 2^n colourings.
 phi = M-weight -3t^2 + (2n-7)t (M from ../versuche/m-allgemein.md) or phi = [t = k] (the conjecture for one k).
Question: has L a local minimum S != T under NNI moves (or under SPR moves)? If not, T is the only minimum (= M / conjecture).
usage: python3 landschaft.py n"""
import sys
import numpy as np
from lib import all_trees, splits, fitch_all

def nni_neighbours(sp, n):
    """split sets of NNI neighbours, computed from the split set only"""
    full = (1 << n) - 1
    sp = set(sp)
    out = []
    # for every internal split A|B (as min side c), find its four sides: maximal splits inside A and inside B
    allm = set()
    for c in sp:
        allm.add(c); allm.add(full ^ c)
    leaves = [1 << i for i in range(n)]
    clusters = allm | set(leaves)
    for c in sp:
        for side in (c, full ^ c):
            pass
        A, B = c, full ^ c
        def children(X):
            subs = [y for y in clusters if y != X and (y & X) == y]
            maxi = [y for y in subs if not any(z != y and (y & z) == y for z in subs)]
            return maxi
        a = children(A); b = children(B)
        if len(a) != 2 or len(b) != 2:
            continue
        for (p, q) in ((a[0], a[1]),):
            for (r, s) in ((b[0], b[1]), (b[1], b[0])):
                new = (sp - {c})
                m = p | r
                new.add(min(m, full ^ m))
                out.append(frozenset(new))
    return out

def main(n):
    trees = all_trees(n)
    keys = [splits(t, n) for t in trees]
    index = {k: i for i, k in enumerate(keys)}
    S_len = np.stack([fitch_all(t, n) for t in trees])  # (#trees, 2^n)
    nb = [[index[x] for x in nni_neighbours(k, n)] for k in keys]
    # one T per shape (by sorted split sizes signature), enough as a quick test
    seen = {}
    for i, t in enumerate(trees):
        sig = tuple(sorted(bin(c).count('1') for c in keys[i]))
        seen.setdefault(sig, i)
    res = {}
    for ti in seen.values():
        t = S_len[ti]
        weights = {'M': -3 * t * t + (2 * n - 7) * t}
        for k in range(1, (n - 3) // 3 + 1):
            weights[f'k={k}'] = (t == k).astype(np.int64)
        for name, w in weights.items():
            L = S_len @ w
            loc = [i for i in range(len(trees)) if i != ti and all(L[j] >= L[i] for j in nb[i])]
            strict_bad = [i for i in loc if L[i] <= L[ti]]
            r = res.setdefault(name, [0, 0, 0])
            r[0] += 1; r[1] += len(loc); r[2] += len(strict_bad)
    for name, (cnt, loc, bad) in res.items():
        print(f'n={n} weight {name}: shapes {cnt}, local NNI minima S != T in total: {loc}, of them with L(S) <= L(T): {bad}')

if __name__ == '__main__':
    main(int(sys.argv[1]))
