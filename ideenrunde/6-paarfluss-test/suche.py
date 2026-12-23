"""Search for violations of the pair flow on value cells (t,s) = (l(x,T), l(x,S)); floating point, exact confirmation is done by verify.py.
Trees: r copies of a block on a common balanced skeleton.  Necessary condition only: steps of at most q leaves move t and s by at most q each.
  suche.py first T S q rmin rmax [file]   smallest number of copies with a violation at k = floor((n-3)/3); writes the cut
  suche.py table T S n1,n2,...            correlation, change of both halves, share of weight that can be placed for q = 1,2,3,4,6, free zero line
  suche.py climb b r seed seconds         looks for blocks of b leaves with a small ratio (simple cut t <= k-1 < s)
  suche.py control                        n = 8, k = 2: the pairs where T loses must be flagged, all others with a true flow must not"""
import random, sys, time
from itertools import product
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order, maximum_flow
from joint import fitch, leaves, parse


def base(T, S):
    b, d = len(leaves(T)), {}
    for x in product((0, 1), repeat=b):
        p, i = fitch(T, x); q, j = fitch(S, x); z = d.setdefault((p, q), {}); z[i, j] = z.get((i, j), 0) + 2.0 ** -b
    return b, d


def joint(b, d, r):                                         # joint distribution of (t,s) by evaluation at roots of unity
    n = b * r; L = n // 2 + 1; w = np.exp(-2j * np.pi * np.arange(L) / L); X, Y = w[:, None], w[None, :]
    memo = {1: {k: sum(c * X ** i * Y ** j for (i, j), c in v.items()) * np.ones((L, L)) for k, v in d.items()}}
    def go(r):
        if r not in memo:
            A, B, o = go(r // 2), go(r - r // 2), {}
            for (a, b), P in A.items():
                for (c, e), Q in B.items():
                    I, J = a & c, b & e; k = (I or a | c, J or b | e); v = P * Q
                    if not I: v = v * X
                    if not J: v = v * Y
                    o[k] = o[k] + v if k in o else v
            memo[r] = o
        return memo[r]
    return n, np.fft.ifft2(sum(go(r).values())).real


def weight(i, j, h, line=None): return np.where((i <= h) != (j <= h), np.abs(j - (h + .5 if line is None else line)), 0)


def stat(n, N, k):
    i, j = np.meshgrid(np.arange(len(N)), np.arange(len(N)), indexing='ij'); up = i < j
    a = [2 * (N * weight(i, j, h) * u).sum() for u in (up, ~up) for h in (k - 1, k)]; m = (N * i).sum(); rho = ((N * i * j).sum() - m * m) / ((N * i * i).sum() - m * m)
    c = N[k + 1, k] + 3 * N[k + 1, k - 1] + 5 * N[k + 1, k - 2]
    return dict(rho=rho, dA=a[1] - a[0], dB=a[3] - a[2], corner=c, simple=(a[1] + c) / a[0], R=(a[1] + a[3]) / (a[0] + a[2]))


def cells(N, k, q=2, c=None, eps=1e-11):
    """share of the source weight that fits, and the minimum cut.  c: distance of the zero lines m_(k-1) = k-c/2, m_k = k+c/2 (None: k-1/2, k+1/2)"""
    m = len(N); i, j = np.meshgrid(np.arange(m), np.arange(m), indexing='ij')
    if c == 'mean': a, b = (N * np.where((i <= h) != (j <= h), np.abs(i - j), 0) for h in (k - 1, k))     # averaged weight |s-t| (up to the factor 2)
    else: a = N * weight(i, j, k - 1, None if c is None else k - c / 2); b = N * weight(i, j, k, None if c is None else k + c / 2)
    a = np.where(a > eps, a, 0); b = np.where(b > 0, b, 0); sc = 1.5e9 / max(a.sum(), b.sum()); a = np.floor(a * sc).astype(np.int64); b = np.floor(b * sc).astype(np.int64)
    sa, sb = np.argwhere(a > 0), np.argwhere(b > 0); ib = -np.ones((m, m), int); ib[b > 0] = np.arange(len(sb)); na, nb = len(sa), len(sb); s, t = na + nb, na + nb + 1
    U, V, C = [np.full(na, s), na + np.arange(nb)], [np.arange(na), np.full(nb, t)], [a[a > 0], b[b > 0]]
    for di in range(-q, q + 1):
        for dj in range(-q, q + 1):
            p = sa + [di, dj]; ok = np.where(((p >= 0) & (p < m)).all(1))[0]; z = ib[p[ok, 0], p[ok, 1]]; U.append(ok[z >= 0]); V.append(na + z[z >= 0]); C.append(np.full((z >= 0).sum(), 2 * 10 ** 9))
    G = csr_matrix((np.concatenate(C).astype(np.int32), (np.concatenate(U), np.concatenate(V))), shape=(t + 1, t + 1))
    f = maximum_flow(G, s, t); R = G - f.flow; R.eliminate_zeros(); reach = breadth_first_order(R, s, return_predecessors=False)
    return f.flow_value / a.sum(), sa[reach[reach < na]]


def rtree(b, rnd):
    f = list(range(b)); rnd.shuffle(f)
    while len(f) > 1: x = f.pop(rnd.randrange(len(f))); j = rnd.randrange(len(f)); f[j] = (x, f[j])
    return f[0]


def swap(t, x, y): return (y if t == x else x if t == y else t) if isinstance(t, int) else (swap(t[0], x, y), swap(t[1], x, y))


if __name__ == '__main__':
    cmd, a = sys.argv[1], sys.argv[2:]
    if cmd == 'first':
        b, d = base(parse(a[0]), parse(a[1])); q = int(a[2])
        for r in range(int(a[3]), int(a[4]) + 1):
            if b * r % 3: continue
            n, N = joint(b, d, r); k = (n - 3) // 3; v, X = cells(N, k, q)
            if v < 1 - 3e-6:
                print(f'first violation: {r} copies, n={n}, k={k}, share placed {v:.6f}, {len(X)} cells')
                if len(a) > 5: open(a[5], 'w').write(f'{n} {k}\n' + '\n'.join('%d %d' % tuple(x) for x in X))
                break
        else: print('no violation in this range')
    elif cmd == 'table':
        b, d = base(parse(a[0]), parse(a[1]))
        for r in [int(z) // b for z in a[2].split(',')]:
            while b * r % 3: r += 1
            n, N = joint(b, d, r); k = (n - 3) // 3; s = stat(n, N, k); x = np.arccos(s['rho']); good = [c for c in np.arange(.6, 1.21, .02) if cells(N, k, 2, c)[0] > 1 - 1e-7]
            print(f"n={n} k={k} rho {s['rho']:.3f} change up-half {s['dA']:+.4f} (limit {(np.sin(x) - x) / np.pi:+.4f}), down-half {s['dB']:+.4f}, corner {s['corner']:.4f}, R_k/R_(k-1) {s['R']:.4f}; share placed " +
                  ' '.join(f'q={q}: {cells(N, k, q)[0]:.5f}' for q in (1, 2, 3, 4, 6)) + f"; averaged weight q=1: {cells(N, k, 1, 'mean')[0]:.6f}" + (f'; free line works for c = {good[0]:.2f}..{good[-1]:.2f}, sin/x = {np.sin(x) / x:.3f}' if good else '; free line: none'), flush=True)
    elif cmd == 'climb':
        b, r, rnd, secs = int(a[0]), int(a[1]), random.Random(int(a[2])), float(a[3]); t0 = time.time(); best = 9; cur, cv, stale = None, 9, 0
        while time.time() - t0 < secs:
            if cur is None or stale > 60: T, S, cv, stale = rtree(b, rnd), rtree(b, rnd), 9, 0
            else: T, S = cur[0], swap(cur[1], *rnd.sample(range(b), 2)) if rnd.random() < .8 else rtree(b, rnd)
            n, N = joint(*base(T, S), r); v = stat(n, N, (n - 3) // 3)['simple']
            if v < cv: cur, cv, stale = (T, S), v, 0
            else: stale += 1
            if v < best: best = v; print(f'{v:.5f} n={n} T={T} S={S}'.replace(', ', ','), flush=True)
    else:
        rnd = random.Random(1); cnt = [0, 0, 0]; pairs = [(rtree(8, rnd), rtree(8, rnd)) for _ in range(150)]
        pairs += [(parse('(((0,1),(2,3)),((4,5),(6,7)))'), parse('(((0,1),(4,5)),((2,3),(6,7)))')), (parse('(((0,2),(1,3)),((4,6),(5,7)))'), parse('(((0,2),(4,6)),((1,3),(5,7)))'))]   # four cherries: T loses
        for _ in range(450): T = rtree(8, rnd); pairs.append((T, swap(T, *rnd.sample(range(8), 2))))
        for T, S in pairs:
            n, N = joint(*base(T, S), 1); R = [(N * weight(*np.meshgrid(np.arange(5), np.arange(5), indexing='ij'), h)).sum() for h in (1, 2)]
            if R[0] < 1e-9: continue
            lose = R[1] < R[0] - 1e-9; flag = cells(N, 2)[0] < 1 - 1e-6; cnt[0] += lose; cnt[1] += lose and flag; cnt[2] += flag and not lose
        print(f'n=8, k=2: T loses in {cnt[0]} of {len(pairs)} pairs, flagged {cnt[1]}; flagged although T does not lose: {cnt[2]}')
