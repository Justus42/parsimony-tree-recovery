"""python3 check_region.py REGION.json W [b|a|f]  (parts, default all; b: R into R, a: small states, f: bounds) : checks the region of pull request 99 with own matrices (links.py) and a
different argument: all vertices of R by solving all 5-subsets of facets, then every linear form at every vertex.
Floating point with reported margins for (b), (c); exact integers for the states with n <= 8."""
import itertools, json, sys, time
import numpy as np
from links import Table, start

reg, W, PART = json.load(open(sys.argv[1])), int(sys.argv[2]), sys.argv[3] if len(sys.argv) > 3 else 'baf'
D, s, N0 = np.array(reg["D"], float), np.array(reg["s"], float) / 1e8, reg["N0"]
t0 = time.time()

# --- vertices of R from all 5-subsets
K, V = len(D), []
combos = np.array(list(itertools.combinations(range(K), 5)), dtype=np.int16)
scale = np.linalg.norm(D, axis=1)
Dn, sn = D / scale[:, None], s / scale
sing = 0
for part in np.array_split(combos, len(combos) // 200000 + 1):
    A = Dn[part]
    det = np.linalg.det(A)
    ok = np.abs(det) > 1e-9
    sing += (~ok).sum()
    X = np.linalg.solve(A[ok], sn[part[ok]][:, :, None])[:, :, 0]
    X = X[(X @ Dn.T <= sn + 1e-9).all(1)]
    V.append(X)
V = np.vstack(V)
V = V[np.unique(np.round(V, 8), axis=0, return_index=True)[1]]
print("facets %d, bases %d (%d singular), vertices %d, box %s .. %s, %d s" %
      (K, len(combos), sing, len(V), V.min(0).round(4), V.max(0).round(4), time.time() - t0), flush=True)
from scipy.optimize import linprog
for i in range(5):                                          # bounded, and the LP optimum is among the vertices
    for sg in (1, -1):
        c = np.zeros(5); c[i] = sg
        r = linprog(c, A_ub=Dn, b_ub=sn, bounds=[(None, None)] * 5)
        assert r.status == 0 and abs(r.fun - (sg * V[:, i]).min()) < 1e-7
rng = np.random.default_rng(1)
for _ in range(300):
    c = rng.normal(size=5)
    r = linprog(c, A_ub=Dn, b_ub=sn, bounds=[(None, None)] * 5)
    assert abs(r.fun - (V @ c).min()) < 1e-7

# --- y = (x, eps, n eps, 1), x = (N1, N2, B1, B2, B3) / 2^n; own lift to (N, B) / 2^n
# P(message 0) = 1/3 + 2/3 eps, E(3t-n) = -2/3 (1-eps), E(3t-n; message != 0) = -8/9 + eps (8/9 - 2/3 n)
P = np.array([1, 2, 6, 7, 8])
L = np.zeros((10, 8))
und, mean, dec = np.zeros(8), np.zeros(8), np.zeros(8)
und[[5, 7]] = 2 / 3, 1 / 3
mean[[5, 7]] = 2 / 3, -2 / 3
dec[[5, 6, 7]] = 8 / 9, -2 / 3, -8 / 9
I = np.eye(8)
L[1], L[2], L[6], L[7], L[8] = I[0], I[1], I[2], I[3], I[4]
L[3] = L[2]                                                 # same distribution of the message in T and S
L[4] = und - L[3]
L[0] = I[7] - L[1:5].sum(0)
L[5] = dec - L[6] - L[7]
L[9] = mean - L[5:9].sum(0)


def lift_check(x, n):
    eps = (-0.5) ** n
    y = np.r_[x[P] / 2.0 ** n, eps, n * eps, 1]
    assert np.allclose(L @ y, x / 2.0 ** n, atol=1e-12), (x, n)


tabs = {w: Table(w) for w in range(1, W + 1)}
maps, forms = {}, {}                                       # maps[w leaves], forms[(leaves, d)] on (N, B), integers
nm = 0
for w, tab in tabs.items():
    # symmetry: all T, all S, but only nondecreasing block sizes
    off = ~np.eye(len(tab.trees), dtype=bool)
    for sizes in itertools.combinations_with_replacement((1, 2, 3), w):
        q = sum(sizes)
        M = tab.matrices(sizes).reshape(-1, 100)
        nm += len(M)
        maps.setdefault(q, []).append(np.unique(M, axis=0))
        if w > 1:
            for d in range(1, 9):
                R = tab.moments(sizes, d)[off]
                f = -(100 * R[:, 1] + 694 * R[:, 0])       # f = f_int / (1800 2^(n+q+d))
                forms.setdefault((q, d), []).append(np.unique(f, axis=0))
maps = {q: np.unique(np.vstack(v), axis=0).reshape(-1, 10, 10) for q, v in sorted(maps.items())}
forms = {k: np.unique(np.vstack(v), axis=0) for k, v in forms.items()}
print("own maps: %d triples, %d distinct 10x10, %d s" % (nm, sum(map(len, maps.values())), time.time() - t0), flush=True)

# --- distinct maps in the reduced coordinates
red = {q: np.unique(np.round((M[:, P].astype(float) @ L) / 2.0 ** q, 12), axis=0) for q, M in maps.items()}
print("distinct reduced maps:", sum(map(len, red.values())), flush=True)
worst = np.inf
box = np.array([2.0 ** -N0, N0 * 2.0 ** -N0])
tot = 0
for q, A in (red.items() if 'b' in PART else ()):
    for part in np.array_split(A, len(A) // 50 + 1):
        F = np.einsum("ki,mij->mkj", D, part)               # facet k after the map
        top = (F[:, :, :5] @ V.T).max(2) + np.abs(F[:, :, 5]) * box[0] + np.abs(F[:, :, 6]) * box[1] + F[:, :, 7]
        worst = min(worst, ((s - top) / scale).min())
        tot += top.size
print("(b) R into R: %d inequalities, smallest slack %.3e (distance), %d s" % (tot, worst, time.time() - t0), flush=True)

# --- all states with n <= 8, exact
S = {}
for n in range(1, N0):
    X = [start(n)[None]] if n <= 3 else []
    X += [(np.einsum("mij,sj->msi", M, S[n - q])).reshape(-1, 10) for q, M in maps.items() if n - q in S]
    S[n] = np.unique(np.vstack(X), axis=0)
    assert (S[n][:, :5].sum(1) == 2 ** n).all()
    for x in S[n][:50]:
        lift_check(x, n)
    assert (S[n][:, 2] == S[n][:, 3]).all()
print("states:", {n: len(v) for n, v in S.items()}, flush=True)
slack, cnt = np.inf, 0
Di, si = np.array(reg["D"], np.int64), np.array(reg["s"], np.int64)
bound = {}
for n, X in (S.items() if 'a' in PART else ()):
    for q, M in maps.items():
        if n + q < N0:
            continue
        lim = si / 1e8 * 2.0 ** (n + q)
        for part in np.array_split(M[:, P], len(M) // 500 + 1):
            DM = np.einsum("ki,mij->kmj", Di, part).astype(float).reshape(-1, 10)
            top = (DM @ X.T.astype(float)).max(1).reshape(K, -1).max(1)     # integers below 2^53, exact
            assert np.abs(DM).max() * np.abs(X).max() * 10 < 2 ** 53
            slack = min(slack, ((lim - top) / lim).min())
            cnt += len(part) * len(X)
print("(a) %d images with n >= %d, smallest relative slack %.3e, %d s" % (cnt, N0, slack, time.time() - t0), flush=True)
assert worst > 1e-9 and slack > 1e-9

# --- bounds for f, d = 1..8 directly
for d in (range(1, 9) if 'f' in PART else ()):
    lowR = lowS = lowF = np.inf
    for (q, dd), f in forms.items():
        if dd != d:
            continue
        den = 1800 * 2.0 ** (q + d)
        g = f.astype(float) @ L / den
        for part in np.array_split(g, len(g) // 5000 + 1):
            lowR = min(lowR, ((part[:, :5] @ V.T).min(1) - np.abs(part[:, 5]) * box[0] - np.abs(part[:, 6]) * box[1]
                              + part[:, 7]).min())
        for n, X in S.items():
            for part in np.array_split(f, len(f) // 20000 + 1):
                lowS = min(lowS, (part.astype(float) @ X.T).min() / den / 2.0 ** n)
        for n in (1, 2, 3):
            lowF = min(lowF, (f @ start(n)).min() / den / 2.0 ** n)
    print("d = %d: f >= %8.4f e-4 on R, %8.4f e-4 on states n <= 8, first link %8.4f e-4" %
          (d, 1e4 * lowR, 1e4 * lowS, 1e4 * lowF), flush=True)
print("%d s" % (time.time() - t0))
