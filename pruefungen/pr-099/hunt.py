"""python3 hunt.py W BEAM STEPS SEED : looks for pairs along a path with small excess e (own model, links.py).
A partial pair is kept as (state, E[d], H[d]) for d = 1, 2, 3 leaves in the closing right block, with
e = E / H. Larger right blocks follow from f(d) = 3/4 f(d-2) + 1/4 f(d-3). Floating point search; the best
pairs are recomputed from all 2^n characters (n <= 20) by brute()."""
import itertools, sys
import numpy as np
from links import Table, normal, sankoff, combine, start, VEC


def costs(tree, X):
    """all characters at once: cost pair arrays of a rooted tree, X[i] = colour of leaf i (0/1)"""
    if not isinstance(tree, tuple):
        return np.where(X[tree] == 0, 0, 50), np.where(X[tree] == 1, 0, 50)
    a, b = costs(tree[0], X), costs(tree[1], X)
    down = lambda c: (np.minimum(c[0], c[1] + 1), np.minimum(c[1], c[0] + 1))
    a, b = down(a), down(b)
    return a[0] + b[0], a[1] + b[1]


def brute(T, S, n):
    """e(T, S) from the definition: H = sum z^t (s - t) / (1 - z), exact integers"""
    N = np.arange(2 ** n, dtype=np.int64)
    X = [((N >> i) & 1).astype(np.int8) for i in range(n)]
    t, s = np.minimum(*costs(T, X)), np.minimum(*costs(S, X))
    c = np.bincount(t, weights=s - t, minlength=n + 1).astype(np.int64)     # coefficients of (1 - z) H
    h = np.cumsum(c)
    assert h[-1] == 0
    return (h * np.arange(len(h))).sum() / h.sum() - (n - 5) / 3, h


def assemble(first, plan, last):
    """plan: list of (tree_T, tree_S, sizes). Returns leaf-labelled rooted trees T, S and n"""
    k = [0]

    def blk(d):
        t = k[0]
        k[0] += 1
        for _ in range(d - 1):
            t = (t, k[0])
            k[0] += 1
        return t

    def sub(tree, arms):
        return arms[tree] if not isinstance(tree, tuple) else (sub(tree[0], arms), sub(tree[1], arms))
    T = S = blk(first)
    for a, b, sizes in plan:
        bl = [blk(d) for d in sizes]
        T, S = sub(a, [T] + bl), sub(b, [S] + bl)
    r = blk(last)
    return (T, r), (S, r), k[0]


def all_links(W):
    """rows (matrix, forms for E, forms for H), and (w, T, S, sizes, leaves) for every different link"""
    rows, info = [], []
    for w in range(1, W + 1):
        tab = Table(w)
        for sizes in itertools.combinations_with_replacement((1, 2, 3), w):
            q = sum(sizes)
            n = len(tab.trees)
            M = tab.matrices(sizes).reshape(n * n, 100) / 2.0 ** q
            R = [tab.moments(sizes, d).reshape(n * n, 2, 10) / 2.0 ** (q + d) for d in (1, 2, 3)]
            E = np.stack([-r[:, 1] / 18 - 7 * r[:, 0] / 18 for r in R], 1)
            H = np.stack([-r[:, 0] / 3 for r in R], 1)
            Z = np.concatenate([M, E.reshape(n * n, 30), H.reshape(n * n, 30)], 1)
            if w > 1:                                       # T = S once is enough, from w = 1
                keep = np.flatnonzero(~np.eye(n, dtype=bool).ravel())
            else:
                keep = np.arange(1)
            _, i = np.unique(np.round(Z[keep], 11), axis=0, return_index=True)
            keep = keep[i]
            rows.append(Z[keep])
            info += [(w, k // n, k % n, sizes, q) for k in keep]
    Z = np.vstack(rows)
    q = np.array([i[4] for i in info])
    reb = np.array([i[0] > 1 for i in info]).astype(int)
    return Z, info, q, reb


def main(W, beam, steps, seed):
    rng = np.random.default_rng(seed)
    Z, info, q, reb = all_links(W)
    tabs = {w: Table(w).trees for w in range(1, W + 1)}
    print("%d different links" % len(Z), flush=True)
    M, E, H = Z[:, :100].reshape(-1, 10, 10), Z[:, 100:130].reshape(-1, 3, 10), Z[:, 130:].reshape(-1, 3, 10)
    # partial pairs
    X = np.array([start(n) / 2.0 ** n for n in (1, 2, 3)])
    A, B = np.zeros((3, 3)), np.zeros((3, 3))
    nn, cnt = np.array([1, 2, 3]), np.zeros(3, int)
    hist = [(n,) for n in (1, 2, 3)]
    best = {}

    def ext(F):
        F = list(F.T)
        while len(F) < 3 * W + 3:
            F.append(0.75 * F[-2] + 0.25 * F[-3])
        return np.array(F).T                                # column d - 1
    for step in range(steps):
        EA, HB = ext(A), ext(B)
        idx = q[:, None] + np.arange(3)[None]               # q + d - 1
        cE = np.einsum("ldi,si->sld", E, X) + EA[:, idx]
        cH = np.einsum("ldi,si->sld", H, X) + HB[:, idx]
        c = np.minimum(cnt[:, None] + reb[None], 3)
        ns = nn[:, None] + q[None]
        with np.errstate(all="ignore"):
            e = np.where(cH > 1e-12, cE / cH, np.inf)
        pick = []
        for r in (0, 1, 2, 3):
            m = c == r
            if not m.any():
                continue
            for d in range(3):
                v = np.where(m & (ns + d + 1 >= 9), e[:, :, d], np.inf)
                k = int(v.argmin())
                i, j = divmod(k, len(Z))
                if r and v[i, j] < best.get(r, (np.inf,))[0] - 1e-12:
                    best[r] = (v[i, j], hist[i] + (j,), d + 1, int(ns[i, j]) + d + 1)
            v = np.where(m, e.min(2) if r else rng.random(m.shape), np.inf).ravel()
            f = np.where(m, (cE - 0.2 * cH).min(2), np.inf).ravel()        # absolute, favours cheap growth
            for g, num in ((v, beam // 2), (f, beam // 4)):
                k = np.argpartition(g, min(num, g.size - 1))[:num]
                pick.append(k[np.isfinite(g[k])])
            allm = np.flatnonzero(m)
            pick.append(rng.choice(allm, min(len(allm), beam // 8), replace=False))
        k = np.unique(np.concatenate(pick))
        i, j = np.divmod(k, len(Z))
        X, A, B = np.einsum("lab,lb->la", M[j], X[i]), cE[i, j], cH[i, j]
        nn, cnt = ns[i, j], c[i, j]
        hist = [hist[a] + (b,) for a, b in zip(i, j)]
        low = {r: round(float(np.where((cnt == r)[:, None] & (B > 1e-12), A / np.maximum(B, 1e-300), np.inf).min()), 4)
               for r in (1, 2, 3) if (cnt == r).any()}
        print("links %2d: smallest e in the beam by number of rebuilt links (3 = three or more): %s" % (step + 1, low), flush=True)
    for r, (v, h, d, n) in sorted(best.items()):
        plan = [(tabs[info[j][0]][info[j][1]], tabs[info[j][0]][info[j][2]], info[j][3]) for j in h[1:]]
        T, S, nn_ = assemble(h[0], plan, d)
        assert n == nn_
        ex = "brute force %.6f" % brute(T, S, n)[0] if n <= 20 else "n too large for brute force"
        print("best with %s rebuilt links, n = %d: e = %.6f, %s\n   first %d, last %d, plan %s" %
              (r if r < 3 else "three or more", n, v, ex, h[0], d, plan))


if __name__ == "__main__":
    main(*map(int, sys.argv[1:5]))
