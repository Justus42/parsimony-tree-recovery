"""Lemma 3: region R of dicht-am-weg/ with uniform slack for all links with at most 3 blocks, and MID, FIRST, LAST."""
import pickle, sys
from multiprocessing import Pool
import numpy as np
from own import *
L = lift()
N0 = 9


def job(k):
    out = {}
    for tt, ts, sz in ALL[k::4]:
        mp, g = link_forms(tt, ts, sz, L)
        out[(sum(sz), tuple(map(tuple, mp)), tuple(map(tuple, g)))] = tt != ts
    return out


def shape(t):
    """tree up to renaming the blocks (0 is the port); one T-tree per shape is enough, S-tree and sizes run over all"""
    return ("0" if t == 0 else "x") if isinstance(t, int) else "(" + "".join(sorted(map(shape, t))) + ")"


ALL = []
for w in (1, 2, 3):
    first = {}
    for t in rooted(list(range(w + 1))):
        first.setdefault(shape(t), t)
    ALL += [q for q in links(w) if q[0] in first.values()]
if __name__ == "__main__":
    with Pool(4) as p:
        got = {}
        for o in p.map(job, range(4)):
            for k, v in o.items():
                got[k] = got.get(k, False) or v
    maps = {(m, mp) for m, mp, g in got}
    print("links:", len(ALL), "distinct maps:", len(maps))
    (_, _, _), (RD, Rs, RV) = pickle.load(open("/tmp/pr102_regions.pkl", "rb"))
    D, s, V = np.array(RD, float), np.array([float(v) for v in Rs]), np.array([[float(c) for c in v] for v in RV])
    slack, lin = 1e9, []
    for m, mp in maps:
        M = np.array(mp, float)
        R = D @ M
        top = (R[:, :5] @ V.T).max(1) + (abs(R[:, 5]) + N0 * abs(R[:, 6])) / 2**N0 + R[:, 7]
        slack = min(slack, (s - top).min())
        lin.append(M[:, :5])
    print("R -> R: smallest s - max = %.3e (proof needs 5e-8)" % slack)
    norm = np.linalg.norm(D, axis=1)
    rho = 5e-8 / norm.max()
    r = max(np.linalg.norm(V[i] - V, axis=1).max() for i in range(len(V)))
    print("rho = %.2e (Euclid), diameter of R = %.3f, kappa = 1 - %.2e" % (rho, r, 2 * rho / r))
    print("largest spectral radius of a single link: %.4f" % max(max(abs(np.linalg.eigvals(A))) for A in lin))
    rng = np.random.default_rng(1)
    best = 0
    for _ in range(3000):
        P = np.eye(5)
        idx = rng.integers(len(lin), size=rng.integers(2, 5))
        for i in idx:
            P = lin[i] @ P
        best = max(best, max(abs(np.linalg.eigvals(P))) ** (1 / len(idx)))
    print("random products of 2 to 4 links: rate at most %.4f" % best)
    # bounds for one link
    par = lambda n: np.array([(-0.5)**n, n * (-0.5)**n, 1.0])
    low = [1e9] * 5
    for (m, mp, g), reb in got.items():
        if not reb or not any(any(r) for r in g):
            continue
        G = np.array(g, float)
        for d in range(5):
            low[d] = min(low[d], (V @ G[d, :5]).min() - (abs(G[d, 5]) + N0 * abs(G[d, 6])) / 2**N0 + G[d, 7])
    # all states with n <= 8
    S = {n: {(Fr(0),) * 5} if n <= 3 else set() for n in range(1, 9)}
    byn = {}
    for m, mp in maps:
        byn.setdefault(m, []).append(np.array(mp, float))
    S = {}
    for n in range(1, 9):
        rows = [np.zeros((1, 5))] if n <= 3 else []
        for m, Ms in byn.items():
            if n - m in S:
                Y = np.c_[S[n - m], np.tile(par(n - m), (len(S[n - m]), 1))]
                rows.append(np.einsum("mij,sj->msi", np.array(Ms), Y).reshape(-1, 5))
        S[n] = np.unique(np.round(np.vstack(rows), 12), axis=0)
    print("states with n <= 8:", {n: len(v) for n, v in S.items()})
    first = 1e9
    for (m, mp, g), reb in got.items():
        G = np.array(g, float)
        if not G.any():
            continue
        for n in range(1, 9):
            v = np.c_[S[n], np.tile(par(n), (len(S[n]), 1))] @ G.T
            for d in range(5):
                low[d] = min(low[d], v[:, d].min())
        for n in (1, 2, 3):
            first = min(first, (G[2:] @ np.r_[np.zeros(5), par(n)]).min())
    print("f >= (d = 1..5, times 1e4):", [round(float(1e4 * v), 3) for v in low], " FIRST %.3f" % (1e4 * first))
