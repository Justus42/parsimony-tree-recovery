"""Lemma K of BEWEIS.md: Re G(-1/2+iy) >= C*y^2 (+ value at y=0) for 0 <= y <= Y0, all families of parts at once.

usage: kernel_check.py            prints one line per family and piece of the y interval; exits 1 on failure
"""
import sys
from multiprocessing import Pool

import numpy as np

from balls import EPS, ONE, Ball, Cell, jadd, jconst, jmul, jneg

D = 14        # parts 1..D are treated exactly, larger parts as one class
C = 0.125
Y0 = 0.54
Y1 = 0.10     # second derivative is used below Y1, the value itself above
ASTAR = 60    # all-ones family: A = 3..ASTAR exactly, larger A as one class


def lower(b, order):
    """lower bound of Re f (order 0) or of the second y-derivative -Re f'' (order 2) at q = -1/2 + iy"""
    s = -1.0 if order == 2 else 1.0
    return s * b.c.real - b.r * (1 + EPS)


def need(y_hi, order):
    return 2 * C if order == 2 else C * y_hi**2


def ext_bounds(cell):
    """bounds for value and derivatives of a product of any number n >= 0 of further factors"""
    out = []
    n = np.arange(0, 2000.0)
    for F in cell.fac:
        r0, r1, r2 = [float(x.hi().max()) for x in F]
        if r0 >= 0.98:
            out.append((np.inf,) * 3)
            continue
        p1 = r0 ** np.maximum(n - 1, 0)
        p2 = r0 ** np.maximum(n - 2, 0)
        out.append((1.0, float((n * p1 * r1).max()) * (1 + 1e-9), float((n * p1 * r2 + n * (n - 1) * p2 * r1**2).max()) * (1 + 1e-9)))
    return out


def check_multisets(cell, order, target, mmin, mmax=None, first_big=False):
    """all multisets with m >= mmin parts (m <= mmax if given; largest part > D if first_big).
    Returns (ok, smallest lower bound, number of multisets examined, largest m reached)."""
    K = D + 1
    pre = float(lower(cell.pre[order], order))
    ext = ext_bounds(cell) if mmax is None else None
    st = tuple(tuple(Ball(np.full(1, 1.0 if o == 0 else 0.0)) for o in range(3)) for _ in range(3))
    last, m, seen, worst = np.array([K - 1]), 0, 0, np.inf
    while len(last) and (mmax is None or m < mmax):
        cnt = last + 1
        par = np.repeat(np.arange(len(last)), cnt)
        ch = np.arange(len(par)) - np.repeat(np.concatenate(([0], np.cumsum(cnt)[:-1])), cnt)
        if first_big and m == 0:
            par, ch = np.array([0]), np.array([K - 1])
        st = tuple(jmul(tuple(x[par] for x in F), tuple(x[ch] for x in G)) for F, G in zip(st, cell.fac))
        last = ch
        m += 1
        keep = np.ones(len(last), bool)
        if m >= mmin:
            g = jadd(cell.pre, jneg(jmul(cell.c1, st[0])), jneg(jmul(cell.c2, jadd(st[1], jneg(st[2])))))
            v = lower(g[order], order)
            seen += len(v)
            worst = min(worst, float(v.min()))
            if not np.all(v >= target):
                return False, worst, seen, m
            if ext is not None:
                tot = 0.0
                for F, e, c in zip(st, ext, (cell.c1, cell.c2, cell.c2)):
                    a = [x.hi() for x in F]
                    b = [a[0] * e[0], a[1] * e[0] + a[0] * e[1], a[2] * e[0] + 2 * a[1] * e[1] + a[0] * e[2]]
                    c = [x.hi() for x in c]
                    tot = tot + [b[0] * c[0], None, b[2] * c[0] + 2 * b[1] * c[1] + b[0] * c[2]][order]
                keep = ~(pre - tot * (1 + 1e-9) >= target)
        if len(last) > 2_000_000 or m > 60:
            return False, worst, seen, -m
        st = tuple(tuple(x[keep] for x in F) for F in st)
        last = last[keep]
    return True, worst, seen, m


def ones_kernels(cell):
    """F_A for A = 3..ASTAR and the class A > ASTAR (all parts 1, moved block larger than k)"""
    q, u, w = cell.q, cell.u, cell.w
    front = jmul(cell.iw, cell.iu, cell.iu, cell.iu)
    lin = (Ball(1.0) + 2 * q[0], Ball(2.0), Ball(0.0))
    mhalf = tuple(-0.5 * x for x in q)  # -q/2
    qp, up, eta = jmul(q, q, q), jmul(u, u, u), ONE  # q^A, u^A at A = 3; eta runs over (-q/2)^((A-1)/2)
    for A in range(3, ASTAR + 1):
        t = jadd(lin, tuple(-2 * x for x in jmul(qp, q)), jneg(jmul(qp, q, q)), jneg(jmul(w, up, u)))
        if A % 2:
            eta = jmul(eta, mhalf)
            t = jadd(t, jneg(jmul(w, q, eta)))
        yield A, jmul(front, t)
        qp, up = jmul(qp, q), jmul(up, u)
    # A > ASTAR: replace every power by a ball around 0 (the maximum over 400 exponents is the supremum, see balls.py)
    def small(base, n0):
        n, Q, d1 = np.arange(n0, n0 + 400.0), float(base[0].hi()), float(base[1].hi())
        assert Q < 0.95
        r = (Q**n).max(), (n * Q ** (n - 1)).max() * d1, (n * (n - 1) * Q ** (n - 2)).max() * d1**2
        return tuple(Ball(0.0, x * (1 + 1e-9)) for x in r)

    t = jadd(lin, tuple(2 * x for x in small(q, ASTAR + 2)), small(q, ASTAR + 3), jmul(w, small(u, ASTAR + 2)),
             jmul(w, q, small(mhalf, ASTAR // 2)))
    yield ASTAR + 1, jmul(front, t)


def job(a):
    fam, lo, hi, order = a
    cell = Cell(-0.5 + 0.5j * (lo + hi), 0.5 * (hi - lo) * (1 + 1e-9), D)
    t = need(hi, order)
    if fam == "m>=5":
        r = check_multisets(cell, order, t, 5)
    elif fam == "m=3,4":
        r = check_multisets(cell, order, t, 3, 4, True)
    else:
        v = [float(lower(f[order], order)) for _, f in ones_kernels(cell)]
        r = (min(v) >= t, min(v), len(v), ASTAR)
    return a, r, r[1] / (2 if order == 2 else hi**2)


STEP = {"m>=5": (0.001, 0.001), "m=3,4": (0.0005, 0.0005), "ones": (0.001, 0.001)}


def main():
    ok_all = True
    print(f"D={D} C={C} Y0={Y0} Y1={Y1}")
    with Pool(4) as pool:
        for fam in ("m>=5", "m=3,4", "ones"):
            for order, a, b in ((2, 0.0, Y1), (0, Y1, Y0)):
                n = round((b - a) / STEP[fam][0 if order == 2 else 1])
                g = [a + (b - a) * i / n for i in range(n + 1)]
                res = pool.map(job, [(fam, g[i], g[i + 1], order) for i in range(n)], chunksize=2)
                ok = all(r[0] for _, r, _ in res)
                ok_all &= ok
                print(f"{fam:6s} y in [{a},{b}] order {order}: {'OK' if ok else 'FAILED'}  cells {n}, "
                      f"multisets x cells {sum(r[2] for _, r, _ in res)}, most parts {max(abs(r[3]) for _, r, _ in res)}, "
                      f"smallest constant {min(c for _, _, c in res):.4f} (needed {C})", flush=True)
                for x, r, c in [t for t in res if not t[1][0]][:3]:
                    print("   ", x, r)
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
