import sys, random, itertools, time
from flint import fmpz_poly, fmpz_mat, fmpq_mat, fmpq

Z0 = fmpz_poly([0])
ONE = fmpz_poly([1])
z = fmpz_poly([0, 1])


# state: (uT,uS) in {1,-1,0}^2 ; block = (n, {state:(P,Q)})
def leaf():
    return (1, {(1, 1): (ONE, Z0), (-1, -1): (ONE, Z0)})


def mg(a, b):
    if a == 0:
        return b, 0
    if b == 0:
        return a, 0
    return (a, 0) if a == b else (0, 1)


def ev(sh, u):  # shape: int or tuple ; returns message,cost
    if isinstance(sh, int):
        return u[sh], 0
    a, c = ev(sh[0], u)
    b, d = ev(sh[1], u)
    m, e = mg(a, b)
    return m, c + d + e


def combine(ch, shT, shS, root=False):
    n = sum(c[0] for c in ch)
    out = {}
    # only one representative per swap where possible
    for sts in itertools.product(*[list(c[1].items()) for c in ch]):
        uT = [s[0][0] for s in sts]
        uS = [s[0][1] for s in sts]
        f = next((v for s in sts for v in s[0] if v), 0)
        if f < 0:
            continue
        P = ONE
        Q = Z0
        for _, (p, q) in sts:
            P, Q = P * p, P * q + Q * p
        a, ct = ev(shT, uT)
        b, cs = ev(shS, uS)
        Q = Q + (cs - ct) * P
        if ct:
            P = P * z**ct
            Q = Q * z**ct
        o = out.get((a, b), (Z0, Z0))
        out[(a, b)] = (o[0] + P, o[1] + Q)
        if f:
            o = out.get((-a, -b), (Z0, Z0))
            out[(-a, -b)] = (o[0] + P, o[1] + Q)
    return (n, out)


def R(block):
    D = Z0
    for p, q in block[1].values():
        D += q
    r = D // (2 * z * (1 - z))
    assert r * (2 * z * (1 - z)) == D
    return [int(c) for c in r.coeffs()]


def J(*ch):  # common join of two
    return combine(list(ch), (0, 1), (0, 1))


def extr(n, W):
    m = n - 8
    iw = lambda j, i: j >= 0 and i >= 0 and m <= 3 * j + 2 * i <= m + W
    g = [(j, i) for j in range(0, (m + W) // 3 + 1) for i in range(0, (m + W) // 2 + 1) if iw(j, i)]
    return [(j, i) for j, i in g if not (iw(j, i - 1) and iw(j + 1, i - 1))]


def coord(n, R, W=5):
    e = extr(n, W)
    d = max(i + j for j, i in e) + 1
    assert d == len(e)
    if len(R) > d:
        return e, None
    y = fmpz_poly([1, 2])
    pw = [ONE]
    for _ in range(d + 1):
        pw.append(pw[-1] * y)
    A = fmpz_mat(d, d)
    for c, (j, i) in enumerate(e):
        co = pw[i].coeffs()
        for r, v in enumerate(co):
            A[j + r, c] = v
    b = fmpz_mat(d, 1, R + [0] * (d - len(R)))
    x = fmpq_mat(A).solve(fmpq_mat(b))
    return e, [x[i, 0] for i in range(d)]


def check(n, R, W=5):
    e, x = coord(n, R, W)
    if x is None:
        return None
    s = max(abs(v) for v in x)
    mi = min(range(len(x)), key=lambda i: x[i])
    neg = [(e[i], 3 * e[i][0] + 2 * e[i][1] - n + 8) for i in range(len(x)) if x[i] < 0]
    return len(neg), neg[:6]


if __name__ == "__main__":
    c = J(leaf(), leaf())
    fam = {
        "ends3": lambda: combine([c] * 3, ((0, 1), 2), ((0, 2), 1)),
        "ends4": lambda: combine([c] * 4, (0, (1, (2, 3))), (0, ((1, 2), 3))),
        "leaf3": lambda: combine([leaf()] * 3, ((0, 1), 2), ((0, 2), 1)),
        "nni_mid": lambda: combine([c] * 4, (0, (1, (2, 3))), (0, (2, (1, 3)))),
    }
    for nm, f in fam.items():
        b = f()
        while True:
            t0 = time.time()
            b = J(b, b)
            if b[0] > 200:
                break
            r = R(b)
            print(
                nm,
                b[0],
                "W4",
                check(b[0], r, 4),
                "W5",
                check(b[0], r, 5),
                "W6",
                check(b[0], r, 6),
                "W8",
                check(b[0], r, 8),
                "%.1fs" % (time.time() - t0),
                flush=True,
            )
