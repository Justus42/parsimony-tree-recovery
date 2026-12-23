"""Candidate E2: characters with exactly m nonempty states (as partitions). D_{k,m} = sum over partitions with m blocks and
l(.,T)=k of l(.,S)-k. m=2 is Fischer's question, m=k+1 (no homoplasy) is trivial."""
import sys; from lib import *
def run(n):
    ts = all_trees(n)
    P = [[0]]
    for i in range(1, n): P = [p + [j] for p in P for j in range(max(p) + 2)]
    P = np.array(P); m = P.max(1) + 1; c = [1 << P[:, i] for i in range(n)]
    L = np.array([fitch(t, c).astype(np.int8) for t in ts])
    for T in shapes(n, ts):
        t = fitch(T, c); print('n=%d %s' % (n, shape(T, n)))
        for mm in range(2, n):
            r = []
            for k in range(mm - 1, n - 1):
                q = (m == mm) & (t == k)
                if not q.any(): continue
                D = L[:, q].astype(np.int32).sum(1) - k * q.sum(); D = np.delete(D, ts.index(T)); r.append('k=%d:%d/%d' % (k, D.min(), q.sum()))
            print('   m=%d mean t %.2f  ' % (mm, t[m == mm].mean()), ' '.join(r))
for n in map(int, sys.argv[1:]): run(n)
