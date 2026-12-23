"""Independent check of BERICHT.md, section 3, on real trees with S° = T°, by plain Fitch over all colourings (exact integers).
 (a) Delta(T,S) = (1-z) * Sum_E z^{t°}, coefficient by coefficient
 (b) Lambda(T,S) = Sum_E (6 t° - 2n + 10)
 (c) Lambda(T,S) = 12 * 2^(n-2) * Phi(arm sizes) with Phi from certificate.py
Lambda is computed directly from its definition; the arms are read off the tree T°."""
import itertools, random, sys
from certificate import phi

def random_tree(N, rng):
    adj = {0: [1], 1: [0]}
    nx = N
    for l in range(2, N):
        u = rng.choice(list(adj)); v = rng.choice(adj[u])
        attach(adj, (u, v), l, nx); nx += 1
    return adj

def attach(adj, e, leaf, new):
    u, v = e
    adj[u][adj[u].index(v)] = new; adj[v][adj[v].index(u)] = new
    adj[new] = [u, v, leaf]; adj[leaf] = [new]

def copy(adj): return {k: list(v) for k, v in adj.items()}

def length(adj, x):
    def rec(v, p):
        if len(adj[v]) == 1 and p is not None: return {x[v]}, 0
        S, c = None, 0
        for w in adj[v]:
            if w != p:
                A, d = rec(w, v); c += d
                if S is None: S = A
                elif S & A: S = S & A
                else: S = S | A; c += 1
        return S, c
    S, c = rec(adj[0][0], 0)
    return c + (x[0] not in S)

def size(adj, v, p, N):
    return 1 if v < N else sum(size(adj, w, v, N) for w in adj[v] if w != p)

def arms(adj, N, q1, q2, p):
    """subdivide the three edges, find the centre, list hanging sizes along the three arms"""
    a = copy(adj); mark = []
    for idx, e in enumerate((q1, q2, p)):           # points on the same edge are put in series
        u, v = e; w = ('m', idx)
        while v not in a[u]:                        # already subdivided: go to the far piece
            u = next(m for m in mark if u in a[m] and (v in a[m] or any(v in a[k] for k in mark if k in a[m])))
        a[u][a[u].index(v)] = w; a[v][a[v].index(u)] = w; a[w] = [u, v]; mark.append(w)
    def path(s, t):
        st = [(s, [s])]
        while st:
            x, P = st.pop()
            if x == t: return P
            st += [(y, P + [y]) for y in a[x] if len(P) < 2 or y != P[-2]]
    def sz(v, pr): return 1 if len(a[v]) == 1 else sum(sz(w, v) for w in a[v] if w != pr)
    P12, P13, P23 = path(mark[0], mark[1]), path(mark[0], mark[2]), path(mark[1], mark[2])
    cen = next(v for v in P12 if v in P13 and v in P23)
    out = []
    for i in range(3):
        P = path(mark[i], cen); D = []
        for r, v in enumerate(P):
            nxt = P[r + 1] if r + 1 < len(P) else None
            prv = P[r - 1] if r else None
            if v == cen:                            # a marked centre gives that point an empty arm
                break
            D += [sz(w, v) for w in a[v] if w not in (nxt, prv)]
        out.append(tuple(D))
    return out

def main(seed=1, cases=40):
    rng = random.Random(seed); done = same = 0; low = None
    while done < cases:
        N = rng.randint(4, 8); n = N + 2; i, j = N, N + 1
        adj = random_tree(N, rng); adj = {(('v', k) if k >= N else k): [('v', w) if w >= N else w for w in v] for k, v in adj.items()}
        E = [(u, v) for u in adj for v in adj[u] if str(u) < str(v)]
        p, q1, q2 = (rng.choice(E) for _ in range(3))
        same += q1 == q2
        T = copy(adj); attach(T, p, i, 'P'); attach(T, (i, 'P'), j, 'P2')
        S = copy(adj); attach(S, q1, i, 'Q1')
        attach(S, ('Q1', q1[1]) if q1 == q2 else q2, j, 'Q2')
        Lam = Ev = 0; D = {}; H = {}
        sums = lambda dct, k, v: dct.__setitem__(k, dct.get(k, 0) + v)
        for y in itertools.product((0, 1), repeat=N):
            x = dict(enumerate(y)); t0 = length(adj, x)
            for ci, cj in itertools.product((0, 1), repeat=2):
                x[i], x[j] = ci, cj
                t, s = length(T, x), length(S, x)
                Lam += (-3 * t * t + (2 * n - 7) * t) * (s - t); sums(D, t, s - t)
                if (t - t0, s - t0) in ((1, 0), (0, 2)): sums(H, t0, 1); Ev += 6 * t0 - 2 * n + 10
                assert t - t0 in (0, 1) and s - t0 in (0, 1, 2)
        assert all(D.get(k, 0) == H.get(k, 0) - H.get(k - 1, 0) for k in range(n + 1))
        assert Lam == Ev
        a = arms(adj, N, q1, q2, p)
        assert sum(map(sum, a)) == N and sum(not b for b in a) <= 1, a
        f = phi(*a) * 12 * 2 ** N
        assert abs(f - Lam) < 1e-6, (Lam, f, a)
        assert Lam * 8 >= 2 ** n
        low = min(low or 9, Lam / 2 ** n); done += 1
    print(f'{done} random cases (n=6..10, {same} with both leaves on one edge): (a), (b), (c) hold; smallest Lambda/2^n = {low}')

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
