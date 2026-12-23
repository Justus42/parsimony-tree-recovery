"""Excess e for large structured families, estimated from random characters (mean over batches, with standard error).

Usage: python3 families.py n batches seed      (one batch = 2^18 characters)
"""
import sys
import numpy as np


def caterpillar(x):
    t = x[0]
    for y in x[1:]:
        t = (t, y)
    return t


def balanced(x):
    return x[0] if len(x) == 1 else (balanced(x[:len(x) // 2]), balanced(x[len(x) // 2:]))


def uniform(x, rng):
    x = [x[i] for i in rng.permutation(len(x))]
    while len(x) > 1:
        i, j = sorted(rng.choice(len(x), 2, replace=False))
        b, a = x.pop(j), x.pop(i)
        x.append((a, b))
    return x[0]


def length(t, X):
    """Changes on t for all rows at once; bits 1 = a, 2 = b."""
    def rec(v):
        if not isinstance(v, tuple):
            return X[v].copy(), 0
        (p, c), (q, d) = rec(v[0]), rec(v[1])
        both = p & q
        hit = both == 0
        both[hit] = 3
        return both, c + d + hit.astype(np.int16)
    return rec(t)[1]


def families(n, rng):
    x = list(range(n))
    cat, bal, uni = caterpillar(x), balanced(x), uniform(x, rng)

    def relabel(t, p):
        return p[t] if not isinstance(t, tuple) else (relabel(t[0], p), relabel(t[1], p))
    tri = [((3 * i, 3 * i + 1), 3 * i + 2) for i in range(n // 3)] + x[3 * (n // 3):]
    tri2 = [((3 * i, 3 * i + 2), 3 * i + 1) for i in range(n // 3)] + x[3 * (n // 3):]
    c = [(2 * i, 2 * i + 1) for i in range(n // 2)]
    six = [((c[3 * i], c[3 * i + 1]), c[3 * i + 2]) for i in range(len(c) // 3)]
    six2 = [((c[3 * i], c[3 * i + 2]), c[3 * i + 1]) for i in range(len(c) // 3)]
    pairs = [c[i] for i in range(len(c))]
    shift = [c[(i + 1) % len(c)] for i in range(len(c))]
    sw = {i: i for i in x}
    sw[0], sw[n // 2] = n // 2, 0
    local = {i: i ^ 1 for i in x}
    win = {}
    for s in range(0, n, 8):
        block = list(range(s, min(n, s + 8)))
        for a, b in zip(block, rng.permutation(block)):
            win[a] = int(b)
    perm = {i: int(j) for i, j in enumerate(rng.permutation(n))}
    odd = [i for i in x if i % 2] + [i for i in x if i % 2 == 0]
    yield "caterpillar / balanced", cat, bal
    yield "balanced / caterpillar", bal, cat
    yield "uniform / other uniform", uni, uniform(x, rng)
    yield "caterpillar / relabelled at random", cat, relabel(cat, perm)
    yield "balanced / relabelled at random", bal, relabel(bal, perm)
    yield "caterpillar / odd-even order", cat, caterpillar(odd)
    yield "balanced / odd-even order", bal, balanced(odd)
    yield "caterpillar / neighbours swapped", cat, relabel(cat, local)
    yield "caterpillar / shuffled in windows of 8", cat, relabel(cat, win)
    yield "balanced / shuffled in windows of 8", bal, relabel(bal, win)
    yield "caterpillar / one far swap", cat, relabel(cat, sw)
    yield "balanced / one far swap", bal, relabel(bal, sw)
    yield "balanced / one cherry moved far", balanced(pairs), balanced([(pairs[0], pairs[-1])] + pairs[1:-1])
    yield "caterpillar of cherries / shifted by one", caterpillar(pairs), caterpillar(shift)
    yield "balanced triples, each exchanged", balanced(tri), balanced(tri2)
    yield "caterpillar of triples, each exchanged", caterpillar(tri), caterpillar(tri2)
    yield "balanced six-blocks, each exchanged", balanced(six), balanced(six2)
    yield "caterpillar of six-blocks, each exchanged", caterpillar(six), caterpillar(six2)


if __name__ == "__main__":
    n, batches, seed = map(int, sys.argv[1:4])
    acc = {}
    for b in range(batches):
        g = np.random.default_rng(seed * 1000 + b)
        X = (g.integers(0, 2, size=(n, 1 << 18), dtype=np.uint8) + 1)
        for name, T, S in families(n, np.random.default_rng(seed)):
            t, s = length(T, X), length(S, X)
            tau = t - t.mean()
            W = (s - t).astype(float)
            acc.setdefault(name, []).append(((tau * tau * W).mean() - (tau * tau).mean() * W.mean(), (W * W).mean()))
    for name, v in acc.items():
        a = np.array(v)
        e = 17 / 18 - a[:, 0].sum() / a[:, 1].sum()
        r = 17 / 18 - a[:, 0] / a[:, 1].mean()
        print(f"n {n}  {name:45s} e = {e:7.4f} +- {r.std(ddof=1) / len(r) ** .5:.4f}   E[W^2]/n = {a[:, 1].mean() / n:.4f}")
