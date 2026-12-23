"""usage: python3 find_region.py W [seconds] [more directions]      (W = 2 blocks per rebuilt link)
Floating point search for the region B of all built path arms (not part of the proof, certify.py checks it).
Writes armsW.json: integers D [K, 6], s [K], B = {(x, a) : D (x, a) <= s / 10^11}, all D[:, 5] <= 0."""
import json
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import HalfspaceIntersection
from states import Q, SCALE, built, paired, small_states, step, xa

W, LIMIT, N0, ETA = int(sys.argv[1]), float(sys.argv[2]) if len(sys.argv) > 2 else 60, 9, 3e-4
SC = np.array([.05, .2, .02, .05, .08, .02])
CAP = 2.0                                     # a is unbounded above; cut far away for the search only
rng = np.random.default_rng(1)
P = paired(W)
A = np.vstack([v[:, :40].reshape(-1, 5, 8) / (SCALE * 2.0**n) for n, v in P.items()])
F = np.vstack([v[:, 40:].reshape(-1, 3, 8) / (Q * 2.0 ** (n + np.array([3, 4, 5])))[None, :, None] for n, v in P.items()])
rad = np.array([2.0**-N0, N0 * 2.0**-N0])


def extreme(X, m=600):
    h = rng.normal(size=(m, 6)) * rng.choice([.1, 1], size=(m, 6))
    h[:, 5] = -np.abs(h[:, 5]) * rng.choice([0, 1, 5], m)
    best, arg = np.full(m, -np.inf), np.zeros(m, int)
    for a in range(0, len(X), 20000):                  # in pieces, to save memory
        v = X[a:a + 20000] @ (h / SC).T
        i = v.argmax(0)
        w = v[i, np.arange(m)]
        arg, best = np.where(w > best, a + i, arg), np.maximum(best, w)
    return np.unique(arg)


S = small_states(P, N0 - 1)
pts, B = [], {}
for n in range(1, N0 + 14):                   # points that are really reached
    L = []
    for m, rows in P.items():
        src = built(S[n - m]) if n - m in S else B.get(n - m)
        if src is not None and len(src) and n >= N0:
            L.append(step(rows, src, n - m, m))
        if n >= N0 and n - m in (1, 2, 3):
            L.append(built(step(rows, S[n - m][:1], n - m, m)))
    if L:
        Z = np.vstack([z[extreme(xa(z, n), 3000)] for z in L])
        X = xa(Z, n)
        pts.append(X)
        B[n] = Z[extreme(X)]
pts = np.vstack(pts)


def vertices(D, s):
    H = np.r_[np.c_[D[:, :6] * SC, -s], [[0, 0, 0, 0, 0, SC[5], -CAP]]]
    H /= np.linalg.norm(H[:, :6], axis=1)[:, None]
    r = linprog([0] * 6 + [-1], A_ub=np.c_[H[:, :6], np.ones(len(H))], b_ub=-H[:, 6], bounds=[(None, None)] * 7)
    V = np.unique(np.round(HalfspaceIntersection(H, r.x[:6]).intersections * SC, 10), axis=0)
    return V


def tidy(D):
    D = np.array(D) / np.linalg.norm(np.array(D) * SC, axis=1)[:, None]
    D[:, 5] = np.minimum(D[:, 5], 0)
    return np.round(D, 3)


one = np.eye(6)
D = tidy(np.vstack([one[:5], -one, np.c_[rng.normal(size=(15, 5)), np.zeros(15)] / SC,
                    np.c_[rng.normal(size=(25, 5)), -2 * np.abs(rng.normal(size=25))] / SC]))
if len(sys.argv) > 3:                          # directions that matter for the branching, from an earlier run
    D = np.vstack([D, tidy(json.load(open(sys.argv[3])))])
t0 = time.time()
print("%d reached points" % len(pts), flush=True)
while time.time() - t0 < LIMIT:
    ab, sup = np.abs(D) @ SC, (pts @ D.T).max(0)
    G = np.einsum("ki,mij->kmj", D[:, :5], A)[:, :, None, :] + D[:, 5][:, None, None, None] * F[None]
    c = G[..., 7] + np.abs(G[..., 5:7]) @ rad
    s, ok = sup + ETA * ab, False
    for it in range(100):
        V = vertices(D, s)
        R = np.stack([(G[k, ..., :5].reshape(-1, 5) @ V[:, :5].T + D[k, 5] * V[:, 5]).max(1).reshape(c.shape[1:])
                      for k in range(len(D))]) + c
        # common links keep a, so the facet a >= const has no slack at all
        h = R.max((1, 2)) + .01 * ETA * np.abs(D[:, :5]) @ SC[:5]
        if (h <= s + 1e-15).all():
            ok = True
            break
        s = np.maximum(s, h + .1 * ETA * np.abs(D[:, :5]) @ SC[:5])
        if V[:, 5].min() < -.05 or time.time() - t0 > LIMIT:
            break
    growth = ((s - sup) / ab).max()
    print("%4ds %d facets, %d vertices, %s after %d, min a %.5f, growth %.3f" %
          (time.time() - t0, len(D), len(V), "closed" if ok else "open", it, V[:, 5].min(), growth), flush=True)
    if ok:
        gen = rng.integers(0, 2000, len(D))          # generic position, so that all vertices are simple
        json.dump({"N0": N0, "D": np.rint(D * 1000).astype(int).tolist(),
                   "s": [int(np.ceil(v * 1e14)) + int(g) for v, g in zip(s, gen)]},
                  open("arms%d.json" % W, "w"))
        if growth < .1:
            break
    new = []
    for k in np.argsort(-(s - sup) / ab)[:14]:
        i, j = np.unravel_index(R[k].argmax(), R[k].shape)
        new.append(np.r_[G[k, i, j, :5], D[k, 5]])
    new = tidy([v for v in new if np.linalg.norm(v * SC) > 1e-6])
    new = [v for v in new if np.abs((D - v) * SC).max(1).min() > .002]
    if not new:
        break
    D = np.vstack([D, new])
