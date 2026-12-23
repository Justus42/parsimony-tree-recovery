"""One branching with three arms: value of F_delta as a function of the three arm states (BEWEIS.md, Lemma 2).
kind 0: free vertex; kind b = 1, 2, 3: a swap, arms i, j, k and a block with b leaves,
T joins i with j and k with the block, S joins i with the block and j with k."""
import itertools
import numpy as np
from states import DELTA_NUM, Q, lift
from model import MSG, REP, block, evaluate, join

L = np.array([[float(v) for v in r] for r in lift()])          # (p, A) from y = (x, e, n e, 1), theta times 3


def tensor(kind, rebuilt):
    """T[i, j, k]: contribution -1/2 E[theta^2 W] - (7/6 - delta) E[theta W], trilinear in the (p, A) of the arms,
    without second moments of the arms (they cancel) and without the cost difference inside the arms (it is in a)"""
    # theta below is 3 t - n, so F = -(100 E theta^2 W + 694 E theta W) / 1800
    T = np.zeros((10, 10, 10))
    bl = block(kind) if kind else [(1, 0, 0), (0, 0, 0), (0, 0, 0)]
    tt = (((0, 1), 3), 2)
    ts = (((0, 3), 1), 2) if rebuilt else tt
    if not kind:
        tt = ts = ((0, 1), 2)
    signed = [(c, sg * u, sg * v, 0.5 if (u, v) != (0, 0) else 1.0) for c, (u, v) in enumerate(REP)
              for sg in ((1, -1) if (u, v) != (0, 0) else (1,))]
    for arms in itertools.product(signed, repeat=3):
        c = [a[0] for a in arms]
        weight = arms[0][3] * arms[1][3] * arms[2][3]
        for b in range(3 if kind else 1):
            m = [v / 2.0**kind for v in bl[b]]
            if not any(m):
                continue
            (r, ct), (q, cs) = (evaluate(t, [a[i] for a in arms] + [MSG[b]]) for t, i in ((tt, 1), (ts, 2)))
            w, h = cs - ct, 3 * ct
            if w == 0:
                continue
            # theta = h + theta_block + sum theta_arm
            e1, e2 = m[1] + h * m[0], m[2] + 2 * h * m[1] + h * h * m[0]
            k = -w * weight / 1800
            T[c[0], c[1], c[2]] += k * (100 * e2 + DELTA_NUM * e1)
            one = k * (200 * e1 + DELTA_NUM * m[0])
            T[c[0] + 5, c[1], c[2]] += one
            T[c[0], c[1] + 5, c[2]] += one
            T[c[0], c[1], c[2] + 5] += one
            two = k * 200 * m[0]
            T[c[0] + 5, c[1] + 5, c[2]] += two
            T[c[0] + 5, c[1], c[2] + 5] += two
            T[c[0], c[1] + 5, c[2] + 5] += two
    return T


def state(x, n):
    """(p, A) from x; n = None: the parity terms e and n e are set to 0"""
    e = 0.0 if n is None else (-0.5) ** n
    o = np.ones(len(x))
    return np.c_[x, e * o, (0.0 if n is None else n * e) * o, o] @ L.T


class Arms:
    def __init__(self, small, V, N0):
        f = [(n, S[:, :5] / 2.0**n, (S[:, 5:] / (Q * 2.0 ** (n + np.array([3, 4, 5])))).min(1)) for n, S in small.items()]
        f.append((None, V[:, :5], V[:, 5]))
        self.y = np.vstack([state(x, n) for n, x, a in f])
        self.a = np.concatenate([a for n, x, a in f])
        self.common = np.vstack([state(np.zeros((1, 5)), n) for n, x, a in f])      # unbuilt arm, same n
        self.kind = np.concatenate([[i] * len(a) for i, (n, x, a) in enumerate(f)])
        self.region = V[:, :5]
        self.N0 = N0


class Junction:
    def __init__(self, kind, arms):
        self.T, self.T0, self.arms = tensor(kind, True), tensor(kind, False), arms
        y, u, T0 = arms.y, arms.common, self.T0
        self.S0 = np.einsum("ijk,ni,pj,qk->npq", T0, y, u, u, optimize=True)       # only arm i built
        self.S1 = np.einsum("ijk,pi,nj,qk->npq", T0, u, y, u, optimize=True)
        self.S2 = np.einsum("ijk,pi,qj,nk->npq", T0, u, u, y, optimize=True)

    def lowest(self, i):
        """minimum over arms j, k of a_i + a_j + a_k + interaction"""
        A, k = self.arms, self.arms.kind
        M = np.einsum("ijk,i->jk", self.T, A.y[i])
        v = A.y @ M @ A.y.T
        v -= self.S0[i][k][:, k] + self.S1[:, k[i], :][:, k] + self.S2[:, k[i], :][:, k].T
        v += A.a[i] + A.a[:, None] + A.a[None]
        return float(v.min())

    def box(self):
        """bound for what the parity terms |e| <= 2^-N0, |n e| <= N0 2^-N0 of arms in B can change"""
        A, N0 = self.arms, self.arms.N0
        r1, r2 = 2.0**-N0, N0 * 2.0**-N0
        o = np.ones(len(A.region))
        z = np.zeros((1, 5))
        small = A.kind < A.kind.max()
        y = [A.y[small]] + [np.c_[A.region, s * r1 * o, t * r2 * o, o] @ L.T for s in (1, -1) for t in (1, -1)]
        u = [A.common[A.kind[small]]] + [np.repeat(np.array([[0, 0, 0, 0, 0, s * r1, t * r2, 1]]) @ L.T, len(o), 0)
                                         for s in (1, -1) for t in (1, -1)]
        y, u = np.vstack(y), np.vstack(u)
        total = 0.0
        for pos in range(3):
            ax = [0, 1, 2]
            ax.remove(pos)
            T, T0 = (np.transpose(t, ax + [pos]) for t in (self.T, self.T0))
            for col, r in ((5, r1), (6, r2)):
                G, G0 = T @ L[:, col], T0 @ L[:, col]
                big = 0.0
                for c in np.array_split(np.arange(len(y)), len(y) // 1500 + 1):
                    v = y[c] @ G @ y.T - y[c] @ G0 @ u.T - u[c] @ G0 @ y.T - u[c] @ G0 @ u.T
                    big = max(big, float(np.abs(v).max()))
                total += r * big
        return total


J = None


def init(junction):
    global J
    J = junction


def lowest(i):
    return J.lowest(i)
