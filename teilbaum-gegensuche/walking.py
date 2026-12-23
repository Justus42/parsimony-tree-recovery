"""K on the family that broke V (a walking cherry), exact integers, every clade U of T.
T = caterpillar with cherries {0,1}, {2,3} at its ends, S = the same with {2,3} hung at leaf 0:
T = ((((0,1),4),5,...,n-1),(2,3)),  S = ((((0,(2,3)),1),4),5,...,n-1).
Transfer along the caterpillar. U is random twice, independently: once in w, once in W.
usage: walking.py   -> smallest K / lead over all U"""
import sys
from fractions import Fraction


def sgn(x):
    return (x > 0) - (x < 0)


def value(n, k, U):
    """2^|U| * sum_x pi_C w(x) W(x), w = [t = k]"""
    def colours(l):
        return [(x, y) for x in (1, -1) for y in ((1, -1) if l in U else (x,))]

    # state (cw, cv, tw, tv, sv): cherry message in w copy and W copy, running messages; value [count, sum of W] per length
    st = {}

    def put(d, key, j, c, s):
        if j <= k:
            row = d.setdefault(key, {})
            a, b = row.get(j, (0, 0))
            row[j] = a + c, b + s

    for x2, y2 in colours(2):
        for x3, y3 in colours(3):
            cw, cv = sgn(x2 + x3), sgn(y2 + y3)
            jc = x2 != x3
            for x0, y0 in colours(0):
                for x1, y1 in colours(1):
                    tw, tv = sgn(x0 + x1), sgn(y0 + y1)
                    s0 = sgn(y0 + cv)
                    W = (y0 * cv == -1) + (s0 * y1 == -1) - (y0 != y1)
                    put(st, (cw, cv, tw, tv, sgn(s0 + y1)), jc + (x0 != x1), 1, W)
    for l in range(4, n):
        new = {}
        last = l == n - 1
        for (cw, cv, tw, tv, sv), row in st.items():
            for x, y in colours(l):
                dj, dW = (tw * x == -1), (sv * y == -1) - (tv * y == -1)
                key = cw, cv, sgn(tw + x), sgn(tv + y), sgn(sv + y) if not last else 0
                for j, (c, s) in row.items():
                    put(new, key, j + dj, c, s + c * dW)
        st = new
    total = 0
    for (cw, cv, tw, tv, _), row in st.items():
        j = k - (cw * tw == -1)
        if j in row:
            c, s = row[j]
            total += s - c * (cv * tv == -1)
    return total


def clades(n):
    order = [0, 1] + list(range(4, n))
    out = [frozenset([l]) for l in range(n)] + [frozenset([2, 3])]
    for m in range(2, len(order)):
        out += [frozenset(order[:m]), frozenset(range(n)) - frozenset(order[:m])]
    return list(dict.fromkeys(out))


def check():
    """plain enumeration for n = 8"""
    import itertools
    def fit(t, x):
        if isinstance(t, int):
            return x[t], 0
        (a, p), (b, q) = fit(t[0], x), fit(t[1], x)
        return sgn(a + b), p + q + (a * b == -1)
    n = 8
    a, b = (0, 1), ((0, (2, 3)), 1)
    for l in range(4, n):
        a, b = (a, l), (b, l)
    a = (a, (2, 3))
    X = list(itertools.product((1, -1), repeat=n))
    t = {x: fit(a, x)[1] for x in X}
    W = {x: fit(b, x)[1] - t[x] for x in X}
    for U in clades(n):
        for k in (1, 2, 3):
            c, d = {}, {}
            for x in X:
                key = tuple(x[l] for l in range(n) if l not in U)
                c[key] = c.get(key, 0) + (t[x] == k)
                d[key] = d.get(key, 0) + W[x]
            assert sum(c[q] * d[q] for q in c) == value(n, k, U)
    print("control n=8: transfer agrees with plain enumeration for all clades")


if __name__ == "__main__":
    check()
    for n in (12, 15, 18, 20, 21, 24, 28, 33, 40):
        ks = sorted({1, 2, 3, (n - 3) // 3} - {0})
        for k in ks:
            if n < 3 * k + 3:
                continue
            lead = value(n, k, frozenset())
            v = [(Fraction(value(n, k, U), 2**len(U) * lead), sorted(U)) for U in clades(n)]
            m = min(v)
            print(f"n={n} k={k}: clades {len(v)}, K<0: {sum(x[0] < 0 for x in v)}, smallest K/lead {float(m[0]):.4f} at |U|={len(m[1])}", flush=True)
