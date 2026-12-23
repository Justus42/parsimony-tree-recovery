"""Search for the certificates (floating point, scipy). Nothing here has to be trusted: check_certificates.py re-checks everything.

Usage: python3 make_certificates.py            writes certificates.json (about 2 minutes on 4 cores)
"""
import json
import math
from fractions import Fraction
from multiprocessing import Pool

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

LINES = [(Fraction(15, 4), 130), (Fraction(7, 2), 200), (Fraction(13, 4), 520)]     # n >= slope*k + offset
START = (Fraction(17, 4), 12)                # known range n >= 17k/4 + 12
Q = 10 ** 5                                  # denominator of the flow tables
P_DEN = 10 ** 7                              # denominator of the growth certificates


# ---------- flow tables ----------
def flow_table(q, L, Rt, Rs, margin=2e-4):
    """f(i,j), h(i,j), g(sign) with i=t-k, j=s-k and the largest eps; None if there is none."""
    R, inf = max(Rt, Rs), np.inf
    lo, hi, I, J, W, rhs = [], [], [], [], [], []

    def var(a, b):
        lo.append(a), hi.append(b)
        return len(lo) - 1

    def ge(terms, c):
        for v, w in terms:
            if w:
                I.append(len(rhs)), J.append(v), W.append(-w)
        rhs.append(-c)

    zero = lambda a, b: a == b or a * b > 0
    sg = lambda a: (a > 0) - (a < 0)
    clip = lambda a: min(max(a, -L), R)
    eps, V, S = var(0, inf), {}, {}
    for i in range(-L, R + 1):
        for j in range(-L, R + 1):
            if zero(i, j):
                continue
            nof = i >= Rt or any(zero(i + 1, j + d) for d in (-1, 0, 1))
            noh = j >= Rs or any(zero(i + d, j + 1) for d in (-1, 0, 1))
            V[i, j] = (var(0, 0 if nof else inf), var(0, 0 if noh else inf))
            if j == -L:
                S[i, j] = (var(0, 0 if nof else inf), var(0, 0 if noh else inf))
    g = {-1: var(0, 0), 0: var(-inf, inf), 1: var(-inf, inf)}
    for (i, j), own in V.items():
        deep = (i, j) in S
        top = [var(0, inf), var(0, inf)]
        slope = [var(0, inf), var(0, inf)] if deep else [None, None]
        for i1 in {i, i - (i == -L), i + (i == R)}:
            for j1 in {j, j - (j == -L), j + (j == R)}:
                m1 = max(0, -L - j1)
                for d in (-1, 0, 1):
                    for c, (a, b) in ((0, (i1 - 1, j1 + d)), (1, (i1 + d, j1 - 1))):
                        key, m = (clip(a), clip(b)), max(0, -L - b)
                        if key not in V:
                            continue
                        row = [(top[c], 1), (V[key][c], -1)]
                        if m1:
                            row.append((slope[c], m1))
                        if key in S:
                            row.append((S[key][c], -m))
                            if m1:
                                ge([(slope[c], 1), (S[key][c], -1)], 0)
                        ge(row, 0)
        row = [(own[0], 1), (own[1], 1), (top[0], -q), (top[1], -q), (g[sg(i)], 1), (g[sg(j)], -1)]
        if i < 0 <= j:
            row.append((eps, -1))
        ge(row, margin - (j if i == 0 else 0))
        if deep:
            ge([(S[i, j][0], 1), (S[i, j][1], 1), (slope[0], -q), (slope[1], -q)], margin * (i >= 0) + (i == 0))
    A = coo_matrix((W, (I, J)), shape=(len(rhs), len(lo))).tocsr()
    c = np.zeros(len(lo))
    c[eps] = -1
    r = linprog(c, A_ub=A, b_ub=rhs, bounds=list(zip(lo, hi)), method="highs")
    if r.status or r.x[eps] < 0.01:
        return None
    n = lambda v: int(round(r.x[v] * Q))
    cells = []
    for (i, j), own in sorted(V.items()):
        base = [n(own[0]), n(own[1])]
        sl = [n(S[i, j][0]), n(S[i, j][1])] if (i, j) in S else [0, 0]
        if any(base + sl):
            cells.append([i, j] + base + (sl if any(sl) else []))
    return {"q": str(Fraction(q).limit_denominator(1000)), "L": L, "R": R, "Q": Q, "eps": int(r.x[eps] * Q) - 5,
            "g": [0, n(g[0]), n(g[1])], "cells": cells}


# ---------- growth of the exceptional sums ----------
def comb(X, Y, z):
    A, B, S, T, U = (X[..., i] for i in range(5))
    a, b, s, t, u = (Y[..., i] for i in range(5))
    return np.stack([A * a + A * s + S * a, T * t + B * u + U * b, z * (T * b + B * t) + S * s,
                     A * a + T * s + S * t, 2 * z * B * b + U * u], -1)


def beam_rate(z, wu, wd, n=90, beam=24):
    """Largest growth rate seen in a beam search over tree shapes (a lower bound, used as a starting point)."""
    rng = np.random.default_rng(0)
    st, g = {1: np.array([[wu, wd, 0, 1., 0]])}, []
    dirs = np.abs(rng.normal(size=(beam, 5)))
    for m in range(2, n + 1):
        C = np.concatenate([comb(st[i][:, None], st[m - i][None], z).reshape(-1, 5) for i in range(1, m // 2 + 1)])
        st[m] = C[np.unique(np.concatenate([(C @ dirs.T).argmax(0), C.argmax(0)]))]
        g.append(math.log(st[m].sum(1).max()))
    return (g[-1] - g[-13]) / 12


def dominate(P, x):
    """(s, weights): the largest s with s*x below a convex combination of the points P."""
    n = len(P)
    r = linprog(np.r_[np.zeros(n), -1], A_ub=np.hstack([-P.T, x[:, None]]), b_ub=np.zeros(5),
                A_eq=[np.r_[np.ones(n), 0]], b_eq=[1], bounds=[(0, None)] * (n + 1), method="highs")
    return (-r.fun, r.x[:-1]) if r.status == 0 else (0, None)


def closure(z, wu, wd, G, rounds=70, cap=70):
    """Finite P whose down-closed convex hull contains leaf/G and all comb(p, p')."""
    P = np.array([[wu, wd, 0, 1., 0]]) / G
    D = np.abs(np.random.default_rng(1).normal(size=(400, 5))) ** 2
    for _ in range(rounds):
        N = comb(P[:, None], P[None], z).reshape(-1, 5)
        if N.max() > 1e3:
            return None
        cand = N[np.unique(np.r_[(N @ D.T).argmax(0), N.argmax(0)])]
        out = [x for x in cand if dominate(P, x)[0] < 1 - 1e-9] or [x for x in N if dominate(P, x)[0] < 1 - 1e-9]
        if not out:
            return P
        P = np.unique(np.round(np.vstack([P, np.array(out) * 1.0001]), 12), axis=0)
        keep = list(range(len(P)))
        for i in list(keep):
            o = [j for j in keep if j != i]
            if o and dominate(P[o], P[i])[0] >= 1 - 1e-9:
                keep = o
        P = P[keep]
        if len(P) > cap:
            return None
    return None


def growth(args):
    """(z, w, kind) -> certificate {G, points, weights}; kind 'u' weights raising leaves by w<1, 'd' lowering ones by w>1."""
    z, w, kind = args
    fz, wu, wd = float(z), float(w) if kind == "u" else 1., float(w) if kind == "d" else 1.
    rate, lo, best = beam_rate(fz, wu, wd), 0, None
    for s in (.0002, .0005, .001, .002, .004, .008, .016):
        P = closure(fz, wu, wd, math.exp(rate + s))
        if P is not None:
            best = (s, P)
            break
        lo = s
    if best is None:
        return args, None
    for _ in range(4):
        mid = (lo + best[0]) / 2
        P = closure(fz, wu, wd, math.exp(rate + mid))
        if P is None:
            lo = mid
        else:
            best = (mid, P)
    shrink = 1e-5                              # room for rounding
    G = math.ceil(math.exp(rate + best[0]) / (1 - 2 * shrink) * 1e9)
    P = best[1] * (1 - shrink)
    ints = np.ceil(P * P_DEN - 0.5).astype(int)
    P = ints / P_DEN
    lam = []
    for i in range(len(P)):
        for j in range(i, len(P)):
            _, l = dominate(P, comb(P[i], P[j], fz))
            l = np.clip(l, 0, None)
            l *= (1 - 1e-7) / max(1., l.sum())
            lam.append([[a, int(x * 10 ** 9)] for a, x in enumerate(l) if x * 10 ** 9 >= 1])
    return args, {"z": str(z), "w": str(w), "kind": kind, "G": [G, 10 ** 9], "den": P_DEN, "points": ints.tolist(), "weights": lam}


# ---------- choice of the cells ----------
def entropy(kap):
    p = kap / (1 - kap)
    return kap * math.log(2) - (1 - kap) * (p * math.log(p) + (1 - p) * math.log(1 - p))


def table_job(a):
    return a, flow_table(*a)


def rate_job(a):
    z, w, kind = a
    return a, beam_rate(float(z), float(w) if kind == "u" else 1., float(w) if kind == "d" else 1.) + 1e-3


def main():
    zs = [Fraction(i, 100) for i in range(8, 76, 4)]
    wu = [Fraction(i, 100) for i in (95, 92, 88, 84, 80, 76, 72, 68, 64, 60)]
    wd = [Fraction(i, 100) for i in (105, 110, 114, 120, 128, 136, 150, 165, 180, 200)]
    with Pool(4) as pool:
        tabs = dict(pool.map(table_job, [(q, 8, rt, rs) for q, rt, rs in (
            (.75, 7, 10), (.78, 8, 13), (.8, 7, 14), (.82, 8, 18), (.84, 9, 20), (.86, 9, 24), (.88, 12, 30), (.9, 14, 36))], chunksize=1))
        tabs = [t for t in tabs.values() if t]
        rates = dict(pool.map(rate_job, [(z, w, "u") for z in zs for w in wu] + [(z, w, "d") for z in zs for w in wd], chunksize=4))
        # cells in kappa = (k-5)/n; each line starts where it meets the known range
        kstart = min((offset - START[1]) / (START[0] - slope) for slope, offset in LINES)
        k0 = (kstart - 5) / (START[0] * kstart + 12)
        end = 1 / min(slope for slope, _ in LINES)
        cuts = [k0] + [Fraction(i, 1000) for i in range(math.ceil(k0 * 1000) + 1, 306, 2)] + [end]
        certs = {}
        while True:                            # repeat the choice with the certified rates until it is stable
            cells, need = [], set()
            for a, b in zip(cuts, cuts[1:]):
                nmin = float(min((5 * slope + offset) / (1 - slope * a) for slope, offset in LINES if slope * a < 1))
                best = None
                for ti, t in enumerate(tabs):
                    q, R = float(Fraction(t["q"])), t["R"]
                    F = max(max(c[2:4]) for c in t["cells"]) / Q
                    sl = max(max(c[4:], default=0) for c in t["cells"]) / Q
                    M = F + sl * (float(b) * nmin + 5)
                    poly = math.log((nmin + 1) * 12288 * (1 + q ** (R + 1)) ** 12 * (12 + 2 * M * Q / t["eps"]))
                    for A in range(68, 92):
                        A = Fraction(A, 200)
                        parts = []
                        for kind, thr, add in (("u", float(A), 0), ("d", q * float(A), -math.log(A))):
                            parts.append(min((max(g - float(c) * math.log(z) - entropy(float(c)) - thr * math.log(w) for c in (a, b)) * nmin
                                              - (R + 5 - (kind == "u")) * math.log(z) + add + .7, (z, w, kind)) for (z, w, k2), g in rates.items() if k2 == kind))
                        val = poly + max(parts)[0] + .7
                        if best is None or val < best[0]:
                            best = (val, ti, A, parts[0][1], parts[1][1])
                print("cell %.4f %.4f n>=%.0f log %.2f table %d A %s" % (a, b, nmin, *best[:3]), flush=True)
                cells.append((a, b) + best[1:])
                need |= set(best[3:])
            new = sorted(x for x in need if x not in certs)
            for x, c in pool.imap_unordered(growth, new, chunksize=1):
                certs[x] = c
                rates[x] = math.log(c["G"][0] / c["G"][1]) if c else 9.
            print(len(new), "new growth certificates", flush=True)
            if not new:
                break
        need = sorted(need)
    used = sorted({c[2] for c in cells})
    out = {"lines": [[str(slope), offset] for slope, offset in LINES], "tables": [tabs[i] for i in used], "growth": [certs[x] for x in need],
           "cells": [{"from": str(a), "to": str(b), "table": used.index(t), "A": str(A), "u": need.index(u), "d": need.index(d)} for a, b, t, A, u, d in cells]}
    with open("certificates.json", "w") as f:
        f.write(json.dumps(out, separators=(",", ":")).replace('{"', '\n{"'))
    print("growth certificates", len(need), "tables", len(used))


if __name__ == "__main__":
    main()
