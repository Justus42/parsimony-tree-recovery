"""Candidate C: own weight z_v in [0,1] for every vertex of T (multi-affine, so only 0/1 weights matter).
Candidate E: r colours."""
import sys; from lib import *
def C(n):
    ts = all_trees(n); c = colour(n); L = np.array([fitch(t, c) for t in ts]); bad = 0; tot = 0; ex = None; mono = 0
    # every rooting: use all labelled T of each shape with different position of leaf 0
    seen = {}
    def rk(t): return '(' + ''.join(sorted(map(rk, t))) + ')' if isinstance(t, tuple) else 'x'
    for t in ts: seen.setdefault(rk(t), t)
    for T in seen.values():
        q = fitch(T, c, True); t = sum(x.astype(np.int64) for x in q); m = sum(x.astype(np.int64) << i for i, x in enumerate(q))
        D = L - t; P = np.zeros((len(ts), 1 << len(q)), np.int64)
        for x in range(len(t)): P[:, m[x]] += D[:, x]
        for i in range(len(q)):
            P = P.reshape(len(ts), -1, 2, 1 << i); P[:, :, 1] += P[:, :, 0]; P = P.reshape(len(ts), -1)
        tot += P.size; b = P < 0; bad += b.sum()
        if b.any() and ex is None: i, j = np.argwhere(b)[0]; ex = (T, ts[i], bin(j), int(P[i, j]))
    print('C n=%d rootings %d tests %d violations %d' % (n, len(seen), tot, bad), ex)
def E(n, r):
    ts = all_trees(n); c = colour(n, r); L = np.array([fitch(t, c) for t in ts]).astype(np.int32)
    for T in shapes(n, ts):
        t = fitch(T, c); N = np.bincount(t); D = np.array([(L[:, t == k].sum(1) - k * N[k]) for k in range(len(N))])
        own = (D == 0).all(0); print('E n=%d r=%d mean t %.3f' % (n, r, t.mean()), 'N', N * r, 'min D_k', [int(d[~own].min()) for d in D], shape(T, n))
if __name__ == '__main__':
    for n in (5, 6, 7): C(n)
    for n, r in ((6, 2), (6, 3), (7, 3), (8,2), (8, 3), (6, 4), (7, 4), (6, 6)): E(n, r)
