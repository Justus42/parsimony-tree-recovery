"""rules.py M K N   which regraftings suffice for claim D?  All shapes t, sizes with sum N, all trees S on M blocks.

For each rule: number of S != T for which NO regrafting allowed by the rule strictly lowers E(S). Rules
starting with R count only S without a common cherry of blocks with T."""
import sys
from itertools import combinations
import numpy as np
from improve_moves import regraftings
sys.path.insert(0, "../gegensuche")
from blocks import _mul, all_trees, automorphisms, block, change_counts, leaves, shapes, splits, states  # noqa

M, K, N = map(int, sys.argv[1:4])
trees = all_trees(M)
sp = [splits(t) for t in trees]
ix = {frozenset(x): i for i, x in enumerate(sp)}
s = states(M)
L = np.array([change_counts(t, s) for t in trees]).astype(np.int64)


def quartets(x):
    """Resolution (0..2) of every 4-set of leaves, from the splits (bit masks)."""
    out = []
    for q in combinations(range(M), 4):
        a, b, c, d = q
        r = -1
        for y in x:
            v = [y >> i & 1 for i in q]
            if sum(v) == 2:
                r = 0 if v[0] == v[1] else 1 if v[0] == v[2] else 2
                break
        out.append(r)
    return out


Q = np.array([quartets(x) for x in sp])
assert (Q >= 0).all()
# moves: rows (from, to, smaller number of blocks on the moved side, number of edges passed)
mv = np.array([(i, ix[frozenset(splits(r))], c, d) for i, t in enumerate(trees) for r, c, d in regraftings(t, M)])
mv = mv[mv[:, 0] != mv[:, 1]]
src, dst, small, dist = mv.T
inc = {x: i for i, x in enumerate(sorted(set().union(*map(set, sp))))}
I = np.zeros((len(trees), len(inc)), np.int32)
for i, x in enumerate(sp):
    I[i, [inc[y] for y in x]] = 1
fails, example, npat = {}, {}, 0
for t in shapes(M):
    me = ix[frozenset(splits(t))]
    auts = automorphisms(t)
    shared = (Q == Q[me]).sum(axis=1)
    common = I @ I[me]
    dq, dc = shared[dst] - shared[src], common[dst] - common[src]
    cherry = np.array([sum(bin(y).count("1") in (2, M - 2) for y in set(x) & set(sp[me])) for x in sp])
    top = np.zeros(len(trees), int); np.maximum.at(top, src, dq)
    top1 = np.zeros(len(trees), int); np.maximum.at(top1, src[small == 1], dq[small == 1])
    rules = {"any regrafting": np.ones(len(src), bool), "one block moves": small == 1, "at most two blocks move": small <= 2,
             "new common split": dc > 0, "no common split lost": dc >= 0, "new common cherry": cherry[dst] > cherry[src],
             "more common quartets": dq > 0, "most common quartets": dq == top[src],
             "one block, more common quartets": (small == 1) & (dq > 0), "one edge (NNI)": dist == 1, "at most two edges": dist <= 2,
             "at most three edges": dist <= 3}
    # rule R: S has no cherry of blocks in common with T, the blocks are then the maximal common subtrees
    rules["R: reduced, one block"] = small == 1
    rules["R, no common split lost"] = (small == 1) & (dc >= 0)
    rules["R, more common quartets"] = (small == 1) & (dq > 0)
    rules["R, at most three edges"] = (small == 1) & (dist <= 3)
    rules["R, most common quartets"] = (small == 1) & (dq == top1[src])
    for cut in combinations(range(1, N), M - 1):
        z = tuple(b - a for a, b in zip((0,) + cut, cut + (N,)))
        if not all(z <= tuple(z[i] for i in p) for p in auts):
            continue
        npat += 1
        w = np.zeros(s.shape[1], np.int64)
        for j in range(s.shape[1]):
            p = [1]
            for i in range(M):
                p = _mul(p, block(z[i])[int(s[i, j] == 3)])
            q = K - int(L[me, j])
            w[j] = p[q] if 0 <= q < len(p) else 0
        E = L @ w - L[me] @ w
        good = E[dst] < E[src]
        for name, mask in rules.items():
            ok = np.zeros(len(trees), bool); ok[src[good & mask]] = True; ok[me] = True
            if name[0] == 'R':
                ok[cherry > 0] = True
            fails[name] = fails.get(name, 0) + int((~ok).sum())
            if not ok.all() and name not in example:
                example[name] = (t, z, trees[int(np.argmin(ok))])
print(f"M={M} n={N} k={K}: {npat} patterns, {len(trees) - 1} trees S each")
for name in rules:
    print(f"  {name:32s} fails {fails[name]:7d}   {example.get(name, '')}")
