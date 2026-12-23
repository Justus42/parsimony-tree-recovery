"""usage: python3 find_region.py W      (W = 3 or 4 blocks per rebuilt link)
Floating point search for the region R (not part of the proof; certify.py checks the result).
Writes regionW.json: integer directions D and bounds s / 10^8 with R = {x : D x <= s / 10^8}."""
import json, sys, time
import numpy as np
from scipy.spatial import HalfspaceIntersection
from forms import SCALE, forms, small_states, ymat, PICK, start

N0, ETA, LIMIT = 9, 2e-6, 300
WMAX = int(sys.argv[1])
SC = np.array([0.1, 0.2, 0.15, 0.2, 0.3])

maps, funs = forms(WMAX)
A = np.vstack([maps[n] / (SCALE * 2.0**n) for n in maps])
F = {d: a / (1800 * SCALE * 2.0 ** b)[:, None] for d, (a, b) in funs.items()}
print("maps", len(A), "forms", {d: len(F[d]) for d in F})
rad = np.array([2.0**-N0, N0 * 2.0**-N0])
rng = np.random.default_rng(1)

# points that are really reached
small = small_states(maps, 6)
V = {n: small[n] / 2.0**n for n in small}
probe = np.vstack([rng.normal(size=(200, 5)) / SC, -np.vstack([rng.permutation(F[d][:, :5])[:60] for d in F]) * 300])
pts = []
for n in range(7, N0 + 14):
    L = []
    for w in maps:
        if n - w in V:
            x = V[n - w]
            e = (-0.5) ** (n - w)
            y = np.c_[x, np.full(len(x), e), np.full(len(x), (n - w) * e), np.ones(len(x))]
            Z = np.einsum("mij,sj->msi", maps[w] / (SCALE * 2.0**w), y).reshape(-1, 5)
            L.append(Z[np.unique((Z @ probe.T).argmax(0))])
    W = np.vstack(L)
    V[n] = W[np.unique((W @ probe.T).argmax(0))]
    if n >= N0:
        pts.append(V[n])
        # start points: every image of a small state
        if n < N0 + 9:
            pts.append(W)
pts = np.unique(np.round(np.vstack(pts), 12), axis=0)
xc = pts.mean(0)


def tidy(D):
    D = D / np.linalg.norm(D * SC, axis=1)[:, None]
    return np.round(D * 1000).astype(int)


def solve(D, s, tl):
    G = np.einsum("ki,mij->kmj", D, A)
    c = G[:, :, 7] + np.abs(G[:, :, 5:7]) @ rad
    H = G[:, :, :5].reshape(-1, 5)
    t = time.time()
    for _ in range(400):
        ve = HalfspaceIntersection(np.c_[D, -s], xc).intersections
        P = np.concatenate([(h_ @ ve.T).max(1) for h_ in np.array_split(H, len(H) // 100000 + 1)])
        P = P.reshape(len(D), -1) + c
        h = P.max(1) + ETA * np.abs(D) @ SC
        if (h - s).max() <= 0 or time.time() - t > tl:
            break
        s = np.maximum(s, h + 0.2 * ETA * np.abs(D) @ SC)
    return s, ve, P, (h - s).max()


D = np.unique(tidy(np.vstack([np.eye(5), -np.eye(5), rng.normal(size=(12, 5)) / SC])), axis=0)
t0 = time.time()
# smallest value for the first rebuilt link (left part is a block with 1, 2 or 3 leaves, right part >= 3)
first = 1e4 * min((F[d] @ (ymat(np.array([[int(start(n)[i]) for i in PICK]]), n)[0] / 2.0**n)).min()
                  for d in (3, 4, 5) for n in (1, 2, 3))
print("first link: min f*1e4 = %.2f" % first)

while time.time() - t0 < LIMIT:
    sup = (pts @ D.T).max(0)
    s, ve, P, g = solve(D, sup + ETA * np.abs(D) @ SC, 60)
    val = {d: (F[d][:, :5] @ ve.T).min(1) + F[d][:, 7] - np.abs(F[d][:, 5:7]) @ rad for d in F}
    lo = {d: 1e4 * val[d].min() for d in F}
    c, last = min(lo[3], lo[4], lo[5]), min(lo[1], lo[2])
    print(len(D), "facets", len(ve), "vertices, closed" if g <= 0 else "vertices, OPEN",
          "min f*1e4:", {d: round(float(lo[d]), 2) for d in lo}, round(time.time() - t0), "s", flush=True)
    if g <= 0 and c > 0.2 and first + last > 1:
        json.dump({"N0": N0, "D": D.tolist(), "s": [int(np.ceil(v * 1e8)) for v in s]},
                  open("region%d.json" % WMAX, "w"))
        break
    new = []
    for d, want in ((1, 1.5 - first), (2, 1.5 - first), (3, 1.0), (4, 1.0), (5, 1.0)):
        for i in np.argsort(val[d])[:6]:
            if val[d][i] * 1e4 < want:
                new.append(-F[d][i, :5])
    for k in np.argsort(-(s - sup) / (np.abs(D) @ SC))[:12]:
        new.append((D[k] @ A[P[k].argmax()])[:5])
    new = np.array([v for v in new if np.linalg.norm(v * SC) > 1e-7])
    D = np.unique(np.vstack([D, tidy(new)]), axis=0)
