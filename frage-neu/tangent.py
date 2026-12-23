"""Candidate SG (supporting line): delta_k = D_k / N_k (mean lead of T on level k). For k in the range n >= 3k+c there is
a line through (k, delta_k) lying above all points (j, delta_j)."""
import sys; from lib import *
def sg(d, N, k, tol=1e-9):
    """slack: min over i<k<j of slope(i,k) - slope(k,j)"""
    K = len(N); lo = np.minimum.reduce([(d[..., k] - d[..., i]) / (k - i) for i in range(k)])
    hi = np.maximum.reduce([(d[..., j] - d[..., k]) / (j - k) for j in range(k + 1, K)]); return lo - hi
if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        ts = all_trees(n); c = colour(n); L = np.array([fitch(t, c).astype(np.uint8) for t in ts]); 
        for c0 in (3, 2, 1):
            tot = bad = 0; ex = None; worst = 9
            for T in shapes(n, ts):
                t = fitch(T, c); N = np.bincount(t).astype(float)
                M = np.stack([(t == k) for k in range(len(N))], 1).astype(np.float32)
                D = L.astype(np.float32) @ M - (N * np.arange(len(N))).astype(np.float32); d = D / N
                for k in range(1, (n - c0) // 3 + 1):
                    if k + 1 >= len(N) : continue
                    q = sg(d, N, k); own = (D == 0).all(1); q[own] = 9; tot += (~own).sum(); b = q < -1e-6; bad += b.sum()
                    if q.min() < worst: worst = q.min(); i = q.argmin(); ex = (k, T, ts[i], D[i].tolist())
            print('n=%d range 3k+%d tests %d violations %d worst slack %.4f' % (n, c0, tot, bad, worst), ex, flush=True)
