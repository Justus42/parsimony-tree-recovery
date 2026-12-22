"""Complex ball arithmetic (numpy) with first and second derivatives, and the quantities of BEWEIS.md section 5.

A Ball is a centre c and a radius r >= 0: the true value lies within r of c. Every operation enlarges r by EPS
relative to the size of the result. EPS = 1e-14 is far above the rounding error of a few double operations (about 1e-15).
A jet is a triple of balls (f, f', f''), derivatives with respect to q.
"""
import numpy as np

EPS = 1e-14


class Ball:
    __slots__ = ("c", "r")

    def __init__(self, c, r=0.0):
        self.c = np.asarray(c, dtype=complex)
        self.r = np.asarray(r, dtype=float) + 0 * self.c.real

    def __add__(self, o):
        o = ball(o)
        c = self.c + o.c
        return Ball(c, (self.r + o.r) * (1 + EPS) + EPS * (np.abs(self.c) + np.abs(o.c)))

    __radd__ = __add__

    def __neg__(self):
        return Ball(-self.c, self.r)

    def __sub__(self, o):
        return self + (-ball(o))

    def __rsub__(self, o):
        return ball(o) + (-self)

    def __mul__(self, o):
        o = ball(o)
        a, b = np.abs(self.c), np.abs(o.c)
        return Ball(self.c * o.c, (a * o.r + b * self.r + self.r * o.r) * (1 + EPS) + EPS * a * b)

    __rmul__ = __mul__

    def inv(self):
        a = np.abs(self.c)
        assert np.all(a > 2 * self.r)
        return Ball(1 / self.c, self.r / (a * (a - self.r)) * (1 + EPS) + EPS / a)

    def sqrt(self):
        """the branch that is continuous on the ball and equals the principal root at the centre"""
        a = np.abs(self.c)
        assert np.all(a > 2 * self.r)
        c = np.sqrt(self.c)
        # t = root of v on that branch: arg(t/c) is below 90 degrees, so |t-c| = |v-c^2|/|t+c| <= r/|c|
        return Ball(c, self.r / np.sqrt(a) * (1 + EPS) + EPS * np.abs(c))

    def hi(self):
        """upper bound of the absolute value"""
        return (np.abs(self.c) + self.r) * (1 + EPS)

    def lo(self):
        """lower bound of the absolute value"""
        return (np.abs(self.c) - self.r) * (1 - EPS) - EPS * np.abs(self.c)

    def __getitem__(self, i):
        return Ball(self.c[i], self.r[i])


def ball(x):
    return x if isinstance(x, Ball) else Ball(x)


def jconst(v):
    return Ball(v), Ball(0.0), Ball(0.0)


def jadd(*js):
    r = js[0]
    for j in js[1:]:
        r = tuple(x + y for x, y in zip(r, j))
    return r


def jneg(a):
    return tuple(-x for x in a)


def jmul(*js):
    a = js[0]
    for b in js[1:]:
        a = (a[0] * b[0], a[1] * b[0] + a[0] * b[1], a[2] * b[0] + 2 * (a[1] * b[1]) + a[0] * b[2])
    return a


def jinv(a):
    i = a[0].inv()
    return i, -(a[1] * i * i), 2 * (a[1] * a[1] * i * i * i) - a[2] * i * i


ONE = jconst(1.0)


def big_power_bounds(Q, a, n0):
    """sup over n >= n0 of |f|, |f'|, |f''| for f = q^n/(1-q), given |q| <= Q < 0.95 and |1-q| >= a.
    The terms n^2 Q^n decrease once n > 2/log(1/Q) (< 40 here), so a finite maximum is the supremum."""
    assert Q < 0.95
    n = np.arange(n0, n0 + 400.0)
    f0 = Q**n / a
    f1 = n * Q ** (n - 1) / a + Q**n / a**2
    f2 = n * (n - 1) * Q ** (n - 2) / a + 2 * n * Q ** (n - 1) / a**2 + 2 * Q**n / a**3
    return [float(f.max()) * (1 + 1e-10) for f in (f0, f1, f2)]


class Cell:
    """All data for q in one ball: factors of one part of size d = 1..D and of the class 'd > D' (index D)."""

    def __init__(self, qc, rad, D):
        q = self.q = (Ball(qc, rad), Ball(1.0), Ball(0.0))
        self.u, self.w = jadd(ONE, q), jadd(ONE, jneg(q))  # 1+q, 1-q
        iu, iw = jinv(self.u), jinv(self.w)
        h = (q[0] * (-0.5)).sqrt()  # H = sqrt(-q/2)
        iq = q[0].inv()
        self.H = (h, h * iq * 0.5, h * iq * iq * (-0.25))
        N, cur = [], ONE  # N_d = 1 + q + ... + q^(d-1)
        for _ in range(D):
            N.append(cur)
            cur = jadd(ONE, jmul(q, cur))
        R = big_power_bounds(float(q[0].hi()), float(self.w[0].lo()), D + 1)
        N.append(tuple(x + Ball(0.0, e) for x, e in zip(iw, R)))
        P = [jadd(ONE, jmul(q, n)) for n in N]  # N_{d+1}
        Ep = [jadd(ONE, jmul(n, jadd(self.H, jconst(-1.0)))) for n in N]  # 1 - N_d + N_d H
        Em = [jadd(ONE, jneg(jmul(n, jadd(self.H, ONE)))) for n in N]  # 1 - N_d - N_d H
        self.fac = [tuple(Ball(np.array([j[o].c for j in F]), np.array([j[o].r for j in F])) for o in range(3))
                    for F in (P, Ep, Em)]
        self.rho = [float(F[0].hi().max()) for F in self.fac]
        iu2 = jmul(iu, iu)
        self.iu, self.iw = iu, iw
        # G = pre - c1*prod P - c2*(prod E+ - prod E-)
        self.pre = jmul((ball(1.0) + 2 * q[0], Ball(2.0), Ball(0.0)), iu2)
        self.c1 = jmul(self.w, iu)
        self.c2 = jmul(self.w, iu2, q, jinv(tuple(2 * x for x in self.H)))
