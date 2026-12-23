"""usage: python3 certify.py W      (W = 3 or 4 blocks per rebuilt link)

Exact proof that, with f = f_delta for delta = 1/100 (BEWEIS.md, section 4),
  (a) R = {x : D x <= s / 10^8} from regionW.json contains every state with n >= N0 leaves,
  (b) f >= -LAST for right blocks d = 1, 2 and f >= MID > 0 for d = 3, 4, 5, on R and on all smaller states,
  (c) f >= FIRST for d >= 3 if the left part is a block with 1, 2 or 3 leaves, and FIRST > LAST.
Floating point is used only to propose which 5 facets of R bound a linear form. The proposal is then
checked with integers: form = sum of nonnegative multiples of the 5 facets, and the bound follows."""
import json, sys, time
from itertools import combinations
from fractions import Fraction as Fr
from math import lcm
import numpy as np
from scipy.spatial import HalfspaceIntersection
from forms import PICK, SCALE, forms, images, small_states, start, ymat

W = int(sys.argv[1])
UNIT = 10**8
t0 = time.time()
reg = json.load(open(sys.argv[2] if len(sys.argv) > 2 else "region%d.json" % W))
N0, D, s = reg["N0"], np.array(reg["D"], np.int64), [int(v) for v in reg["s"]]
K = len(D)
maps, funs = forms(W)
print("W = %d: %d maps, %d forms per right block, region with %d facets, N0 = %d" %
      (W, sum(len(m) for m in maps.values()), len(funs[1][0]), K, N0), flush=True)
assert N0 >= 3


def check_int64(*arrays):
    """float estimate of the largest possible |entry| of the product, far below 2^63"""
    size = 8.0
    for a in arrays:
        size *= float(np.abs(a).max()) + 1
    assert size < 2**62


# --- facets and vertices (proposal only) ---------------------------------------------------------
from scipy.optimize import linprog
sf = np.array(s, float) / UNIT
norm = np.linalg.norm(D, axis=1)
lp = linprog([0] * 5 + [-1], A_ub=np.c_[D, norm], b_ub=sf, bounds=[(None, None)] * 6)
hs = HalfspaceIntersection(np.c_[D, -sf], lp.x[:5])
VERT, BASIS = hs.intersections, [tuple(sorted(int(i) for i in f)) for f in hs.dual_facets]
inverse = {}


def inv(b):
    """(adj, det) with integer entries, adj / det = inverse of D[b], det > 0"""
    if b not in inverse:
        M = [[Fr(int(v)) for v in D[i]] + [Fr(int(i == j)) for j in b] for i in b]
        for c in range(5):
            p = next((r for r in range(c, 5) if M[r][c] != 0), None)
            if p is None:
                inverse[b] = None
                return None
            M[c], M[p] = M[p], M[c]
            M[c] = [v / M[c][c] for v in M[c]]
            for r in range(5):
                if r != c and M[r][c] != 0:
                    M[r] = [x - M[r][c] * y for x, y in zip(M[r], M[c])]
        den = lcm(*[v.denominator for r in M for v in r[5:]])
        inverse[b] = np.array([[int(v * den) for v in r[5:]] for r in M], dtype=object), den
    return inverse[b]


def prove(rows, rhs):
    """rows: integer array [m, 8]. Proves row . y <= rhs (Fractions, one per row) for all x in R, |e| <= 2^-N0,
    |n e| <= N0 2^-N0. Returns the number of rows without proof."""
    best = np.concatenate([(r @ VERT.T).argmax(1) for r in np.array_split(rows[:, :5].astype(float), len(rows) // 50000 + 1)])
    bad = 0
    order = np.argsort(best, kind="stable")
    cuts = np.flatnonzero(np.diff(best[order])) + 1
    for grp in np.split(order, cuts):
        for b in combinations(BASIS[best[grp[0]]], 5):     # one choice, except at vertices with more facets
            if len(grp) == 0:
                break
            got = inv(b)
            if got is None:
                continue
            adj, det = got
            c = rows[grp].astype(object)
            lam = c[:, :5] @ adj                               # row = lam / det . D[b]
            sb = np.array([s[i] for i in b], dtype=object)
            # row.y <= lam.sb / (det UNIT) + (|c5| + N0 |c6|) / 2^N0 + c7
            left = (lam @ sb) * 2**N0 + (abs(c[:, 5]) + N0 * abs(c[:, 6]) + c[:, 7] * 2**N0) * (det * UNIT)
            den = det * UNIT * 2**N0
            done = [bool((v >= 0).all()) and x * rhs[i][1] <= rhs[i][0] * den for i, v, x in zip(grp, lam, left)]
            grp = grp[~np.array(done)]
        bad += len(grp)
    return bad


# --- (a) start and invariance ---------------------------------------------------------------------
small = small_states(maps, N0 - 1)
print("all states with n < %d: %s" % (N0, {n: len(v) for n, v in small.items()}), flush=True)
count = 0
for n, S in small.items():
    for w, M in maps.items():
        if n + w >= N0:
            X = images(M, S, n)
            check_int64(D, X)
            top = (X @ D.T).max(0)
            assert all(int(t) * UNIT <= v * 2 ** (n + w) for t, v in zip(top, s))
            count += len(X)
print("(a) %d start states with n >= %d lie in R" % (count, N0), flush=True)
fail = total = 0
for w, M in maps.items():
    check_int64(D, M)
    for part in np.array_split(M, len(M) // 2000 + 1):
        rows = np.einsum("ki,mij->kmj", D, part).reshape(-1, 8)
        rhs = [(v * SCALE * 2**w, UNIT) for v in s for _ in range(len(part))]
        fail += prove(rows, rhs)
        total += len(rows)
print("(a) R is mapped into R: %d inequalities, %d not proved, %d s" % (total, fail, time.time() - t0), flush=True)
assert fail == 0

# --- (b) lower bounds for f -------------------------------------------------------------------------
low = {}
for d, (rows, ex) in funs.items():
    den = 1800 * SCALE * 2.0**ex
    val = -np.concatenate([(-r[:, :5] @ VERT.T).max(1) for r in np.array_split(rows.astype(float), len(rows) // 20000 + 1)])
    val = (val - (np.abs(rows[:, 5]) + N0 * np.abs(rows[:, 6])) / 2.0**N0 + rows[:, 7]) / den
    cand = Fr(int(np.floor(val.min() * 1e7)) - 1, 10**7)
    bad = prove(-rows, [((-cand).numerator * 1800 * SCALE * 2 ** int(e), cand.denominator) for e in ex])
    assert bad == 0
    for n, S in small.items():
        Y = ymat(S, n)
        check_int64(rows, Y)
        for e in np.unique(ex):
            m = int((rows[ex == e] @ Y.T).min())
            cand = min(cand, Fr(m, 1800 * SCALE * 2 ** (int(e) + n)))
    low[d] = cand
    print("(b) right block with %d leaves: f >= %.3f e-4" % (d, 1e4 * cand), flush=True)
LAST, MID = min(low[1], low[2]), min(low[3], low[4], low[5])

# --- (c) first link -----------------------------------------------------------------------------------
FIRST = None
for d in (3, 4, 5):
    rows, ex = funs[d]
    for n in (1, 2, 3):
        Y = ymat(np.array([[int(start(n)[i]) for i in PICK]]), n)
        for e in np.unique(ex):
            m = Fr(int((rows[ex == e] @ Y.T).min()), 1800 * SCALE * 2 ** (int(e) + n))
            FIRST = m if FIRST is None else min(FIRST, m)
print("(c) first link: f >= %.3f e-4" % (1e4 * FIRST))
assert MID > 0 and FIRST + LAST > 0
print("PROVED for W = %d: sum of f >= FIRST + LAST = %.3f e-4 > 0 for two or more rebuilt links (%d s)" %
      (W, 1e4 * (FIRST + LAST), time.time() - t0))
