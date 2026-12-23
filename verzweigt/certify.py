"""usage: python3 certify.py W [region file] [quick]      (W = 2 blocks per rebuilt link; quick: skip step d)

  (a) exact: the region of ../dicht-am-weg/region3.json (all path states, up to 3 blocks per link) is mapped into itself
      with a uniform slack, which gives the contraction used in BEWEIS.md, Lemma 3
  (b) exact: all vertices of B = {D (x, a) <= s / 10^11} from armsW.json, by pivoting along edges
  (c) exact: every built path arm with n >= N0 leaves lies in B (smaller ones are listed)
  (d) one branching with three built arms: F_delta > 0 (double precision, margin 3 * 10^-3 against
      rounding errors below 10^-11, see BEWEIS.md)."""
import json
import os
import sys
import time
from fractions import Fraction as Fr
from math import gcd
from multiprocessing import Pool

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np                                                     # noqa: E402
from states import Q, SCALE, built, paired, small_states, step, xa     # noqa: E402
from states import start, PICK                                         # noqa: E402

UNIT = 10**11
HERE = os.path.dirname(os.path.abspath(__file__))


def inverse(M):
    """integer adjugate-like matrix and denominator > 0 of an integer matrix, or None"""
    n = len(M)
    R = [[Fr(int(v)) for v in r] + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if R[r][c] != 0), None)
        if p is None:
            return None
        R[c], R[p] = R[p], R[c]
        R[c] = [v / R[c][c] for v in R[c]]
        for r in range(n):
            if r != c and R[r][c] != 0:
                R[r] = [x - R[r][c] * y for x, y in zip(R[r], R[c])]
    den = 1
    for r in R:
        for v in r[n:]:
            den = den * v.denominator // gcd(den, v.denominator)
    return np.array([[int(v * den) for v in r[n:]] for r in R], dtype=object), den


def enumerate_vertices(D, s, first):
    """All vertices of a simple polyhedron by walking along edges, exact. first: a feasible basis.
    Returns dict basis -> (adj, den). Every unbounded edge must point in direction (0, ..., 0, 1).
    The vertices and bounded edges of a pointed polyhedron form a connected graph, so none is missed."""
    DO, sO = D.astype(object), np.array(s, dtype=object)
    found, todo = {}, [tuple(sorted(first))]
    seen = set(todo)
    rays = 0
    while todo:
        b = todo.pop()
        adj, den = inverse(D[list(b)])
        v = adj @ sO[list(b)]                                  # vertex * den (in units of 1 / UNIT)
        gap = sO * den - DO @ v
        tight = np.flatnonzero(gap == 0)
        assert (gap >= 0).all() and len(tight) == 6, "not a simple vertex"
        found[b] = (adj, den)
        speed = -(DO @ adj)                                    # moving away from facet b[i]: direction -adj[:, i]
        for i in range(6):
            best = None
            for k in np.flatnonzero(speed[:, i] > 0):
                g, w = gap[k], speed[k, i]
                if best is None or g * best[1] < best[0] * w:
                    best = (g, w, [k])
                elif g * best[1] == best[0] * w:
                    best[2].append(k)
            if best is None:
                d = -adj[:, i]
                assert not d[:5].any() and d[5] > 0, "unbounded in a wrong direction"
                rays += 1
                continue
            assert len(best[2]) == 1, "tie, not in general position"
            c = tuple(sorted(set(b) - {b[i]} | {int(best[2][0])}))
            if c not in seen:
                seen.add(c)
                todo.append(c)
    return found, rays


def prove(rows, rhs, V, basis, inv, s, N0, unit=UNIT):
    """exact proof of  row[:k] . z + row[k] e + row[k+1] n e + row[k+2] <= rhs[0] / rhs[1]  on the polyhedron,
    for |e| <= 2^-N0, |n e| <= N0 2^-N0; z has k coordinates. The best float vertex proposes the facets;
    checked is row[:k] = sum of nonnegative multiples of these facets. Returns the number of failures."""
    k = V.shape[1]
    values = lambda r: r[:, :k].astype(float) @ V.T                  # noqa: E731
    best = np.concatenate([values(r).argmax(1) for r in np.array_split(rows, len(rows) // 20000 + 1)])
    todo = np.arange(len(rows))
    for attempt in range(40):
        left_over = []
        order = np.argsort(best, kind="stable")
        for grp in np.split(order, np.flatnonzero(np.diff(best[order])) + 1):
            b = basis[best[grp[0]]]
            adj, den = inv[b]
            c = rows[todo[grp]].astype(object)
            lam = c[:, :k] @ adj
            left = (lam @ np.array([s[i] for i in b], dtype=object)) * 2**N0 + \
                (abs(c[:, k]) + N0 * abs(c[:, k + 1]) + c[:, k + 2] * 2**N0) * (den * unit)
            for i, lm, l in zip(todo[grp], lam, left):
                if not ((lm >= 0).all() and l * rhs[i][1] <= rhs[i][0] * (den * unit * 2**N0)):
                    left_over.append(i)
        if not left_over or attempt == 39:
            return len(left_over)
        # nearly equal vertices: try the next best one
        todo = np.array(left_over)
        best = np.argsort(-values(rows[todo]), axis=1)[:, attempt + 1]


def part_a():
    """rerun of ../dicht-am-weg/certify.py, step (a), with right hand sides lowered by 5 * 10^-8"""
    from itertools import combinations
    from scipy.optimize import linprog
    from scipy.spatial import HalfspaceIntersection
    from forms import forms
    reg = json.load(open(os.path.join(HERE, "..", "dicht-am-weg", "region3.json")))
    N0, D, s = reg["N0"], np.array(reg["D"], np.int64), reg["s"]
    sf, norm = np.array(s) / 1e8, np.linalg.norm(D, axis=1)
    x = linprog([0] * 5 + [-1], A_ub=np.c_[D, norm], b_ub=sf, bounds=[(None, None)] * 6).x[:5]
    hs = HalfspaceIntersection(np.c_[D, -sf], x)
    V, basis, inv = [], [], {}
    for v, f in zip(hs.intersections, hs.dual_facets):         # proposals only
        for b in combinations(sorted(int(i) for i in f), 5):
            if b not in inv:
                inv[b] = inverse(D[list(b)])
            if inv[b] is not None:
                V.append(v)
                basis.append(b)
    V = np.array(V)
    bad = total = 0
    for n, M in forms(3)[0].items():
        rows = np.einsum("ki,mij->kmj", D, M).reshape(-1, 8)
        rhs = [((v - 5) * SCALE * 2**n, 10**8) for v in s for _ in range(len(M))]
        bad += prove(rows, rhs, V, basis, inv, s, N0, 10**8)
        total += len(rows)
    print("(a) %d inequalities with slack, %d not proved" % (total, bad), flush=True)
    assert bad == 0


def part_b(D, s):
    from scipy.optimize import linprog
    sf = np.array([v / UNIT for v in s])
    r = linprog(np.r_[np.random.default_rng(3).normal(size=5) * 10, 100], A_ub=D, b_ub=sf, bounds=[(None, None)] * 6, method="highs-ds")
    first = np.argsort(sf - D @ r.x)[:6]
    found, rays = enumerate_vertices(D, s, [int(i) for i in first])
    basis = list(found)
    V = np.array([[float(Fr(int(c), found[b][1] * UNIT)) for c in found[b][0] @ np.array([s[i] for i in b], dtype=object)]
                  for b in basis])
    print("(b) B has %d facets, %d vertices, %d rays; a >= %.6f" % (len(D), len(V), rays, V[:, 5].min()), flush=True)
    return V, basis, found


def part_c(P, D, s, V, basis, inv, N0):
    assert (D[:, 5] <= 0).all()
    S = small_states(P, N0 - 1)
    small = {n: built(S[n]) for n in S if len(built(S[n]))}
    print("(c) built states with n < %d: %s" % (N0, {n: len(v) for n, v in small.items()}), flush=True)
    count = 0
    for n in range(1, N0):
        for m, rows in P.items():
            if n + m < N0:
                continue
            Z = built(step(rows, S[n], n, m))
            if n > 3:                                  # the first link starts from a block with 1, 2 or 3 leaves
                Z = built(step(rows, small[n], n, m))
            elif len(Z) == 0:
                continue
            N = n + m
            # D (x, a_D) <= s for D = 3, 4, 5 with integers
            top = (Z[:, :5] @ D[:, :5].T).max(0)
            for j, d in enumerate((3, 4, 5)):
                assert (float(np.abs(Z[:, :5]).max()) * Q * 2**d * 5 + float(np.abs(Z[:, 5:]).max())) * float(np.abs(D).max()) < 2**62
                val = (Z[:, :5] @ D[:, :5].T) * (Q * 2**d) + Z[:, 5 + j][:, None] * D[:, 5][None]
                assert all(int(t) * UNIT <= v * Q * 2 ** (d + N) for t, v in zip(val.max(0), s))
            count += len(Z)
    bad = total = 0
    for m, rows in P.items():
        M = rows[:, :40].reshape(-1, 5, 8)
        f = rows[:, 40:].reshape(-1, 3, 8)
        for j, d in enumerate((3, 4, 5)):
            # D_x . x_new + D_a (a + f_d(x)) <= s, multiplied by Q 2^(m + d)
            g = np.einsum("ki,mij->kmj", D[:, :5], M) * (Q // SCALE * 2**d) + D[:, 5][:, None, None] * f[None, :, j]
            a = np.broadcast_to((D[:, 5] * (Q * 2 ** (m + d)))[:, None], g.shape[:2])
            R = np.concatenate([g[..., :5], a[..., None], g[..., 5:]], 2).reshape(-1, 9)
            rhs = [(v * Q * 2 ** (m + d), UNIT) for v in s for _ in range(len(rows))]
            bad += prove(R, rhs, V, basis, inv, s, N0)
            total += len(R)
    print("(c) %d start states in B, %d inequalities, %d not proved" % (count, total, bad), flush=True)
    assert bad == 0
    return small


# --- (d) -------------------------------------------------------------------------------------------------
def part_d(small, V, N0):
    import junction as J
    arms = J.Arms(small, V, N0)
    for kind in (0, 1, 2, 3):
        t0 = time.time()
        T = J.Junction(kind, arms)
        box = T.box()
        with Pool(4, initializer=J.init, initargs=(T,)) as p:
            low = min(p.imap_unordered(J.lowest, range(len(arms.a)), chunksize=8))
        name = "free vertex" if kind == 0 else "swap with a block of %d" % kind
        print("(d) %s: %d^3 triples, F >= %.6f - %.6f (parity box), %d s" % (name, len(arms.a), low, box, time.time() - t0), flush=True)
        assert low - box > 3e-3


if __name__ == "__main__":
    W, t0 = int(sys.argv[1]), time.time()
    reg = json.load(open(sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "arms%d.json" % W)))
    N0, D, s = reg["N0"], np.array(reg["D"], np.int64), [int(v) for v in reg["s"]]
    part_a()
    P = paired(W)
    V, basis, inv = part_b(D, s)
    small = part_c(P, D, s, V, basis, inv, N0)
    print("%d s" % (time.time() - t0), flush=True)
    if len(sys.argv) <= 3:
        part_d(small, V, N0)
    print("DONE for W = %d, %d s" % (W, time.time() - t0))
