"""Certificate for Lambda(T,S) > 0 whenever deleting the cherry {i,j} of T makes T and S equal.

See BERICHT.md, section 3.  Three arms meet in one vertex of T° = T-ij = S-ij and lead to q1 (where i sits in S),
q2 (where j sits in S) and p (where the cherry sits in T).  Every arm is a multiset of hanging block sizes.
An arm is a vector (value, derivative) on a finite state set, and
    Phi = Lambda(T,S) / (12 * 2^(n-2))   is trilinear in the three arms.
Claim checked here: Phi > 0 for all arms with at most one of them empty.

Exact (Fractions): operators, fixed vector c, invariance of the convex bodies, gauge of the level-m vectors.
Floating point: LP proposes combinations (then verified exactly); the final minimum over finitely many triples
is taken in double precision, with an explicit rounding bound.
"""
import itertools, sys, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

SIZES = (1, 2, 3)

def block(d):
    """(prob of each sign, prob undecided) and derivatives of the versions scaled by 2^-d and (1+2z)^(-d/2) at z=1."""
    X = [[0], [1], [1]]
    while len(X) <= d:
        a, b = X[-1], [0] + [2 * c for c in X[-2]]
        L = max(len(a), len(b))
        X.append([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)])
    Y = [0] + [2 * c for c in X[d - 1]] if d > 1 else [0]
    val = lambda P: Fr(sum(P), 2 ** d)
    der = lambda P: Fr(sum(i * c for i, c in enumerate(P)), 2 ** d) - Fr(d, 3) * val(P)
    return val(X[d]), val(Y), der(X[d]), der(Y)

def check_blocks(dmax=60):
    """Every size d is a convex combination of the sizes 1,2,3 (coordinates e=(-1/2)^d and d*e, see BERICHT.md)."""
    P = {d: ((Fr(-1, 2)) ** d, d * (Fr(-1, 2)) ** d) for d in SIZES}
    (x1, y1), (x2, y2), (x3, y3) = (P[d] for d in SIZES)
    det = (x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)
    def bary(e, f):
        b = ((e - x1) * (y3 - y1) - (x3 - x1) * (f - y1)) / det
        c = ((x2 - x1) * (f - y1) - (e - x1) * (y2 - y1)) / det
        return 1 - b - c, b, c
    l0 = bary(Fr(0), Fr(0))
    le = [a - b for a, b in zip(bary(Fr(1), Fr(0)), l0)]
    lf = [a - b for a, b in zip(bary(Fr(0), Fr(1)), l0)]
    assert min(l0) > 0
    for d in range(1, dmax + 1):
        e = Fr(-1, 2) ** d
        l = bary(e, d * e)
        assert min(l) >= 0 and sum(l) == 1
        B = [block(s) for s in SIZES]
        assert tuple(sum(l[i] * B[i][k] for i in range(3)) for k in range(4)) == block(d)
    # all larger d: |le| + d|lf| <= 2^d * l0, the left side at most doubles from d to d+1
    assert all(abs(le[i]) + dmax * abs(lf[i]) <= 2 ** dmax * l0[i] for i in range(3))
    return l0

def join(a, b):
    return (0, 1) if a and a == -b else (a or b, 0)

sgn = lambda a: (a > 0) - (a < 0)

def explore(init, step):
    S = [init]
    for k in S:
        for b in (-1, 0, 1):
            k2 = step(k, b)[0]
            if k2 not in S:
                S.append(k2)
    ix = {k: i for i, k in enumerate(S)}
    n = len(S)
    ops = {}
    for d in range(1, 9):                # the proof uses SIZES only, check_formula.py all of them
        x, y, dx, dy = block(d)
        P = [[Fr(0)] * n for _ in range(n)]
        Q = [[Fr(0)] * n for _ in range(n)]
        for k in S:
            for b, v, dv in ((1, x, dx), (-1, x, dx), (0, y, dy)):
                k2, c = step(k, b)
                P[ix[k2]][ix[k]] += v
                Q[ix[k2]][ix[k]] += dv + c * v
        ops[d] = (P, Q)
    return S, ops

def q_step(k, b):
    # state: message m, message q with an extra '+' leaf at the far end, extra cost e
    m, q, e = k
    m2, c = join(m, b)
    q2, c2 = join(q, b)
    return (m2, q2, e + c2 - c), c

def p_step(k, b):
    # state: message m, and the state of T° at p as a function of the message g coming in from the centre
    m, f = k
    m2, c = join(m, b)
    return (m2, tuple(f[join(g, b)[0] + 1] for g in (-1, 0, 1))), c

class Arm:
    def __init__(self, init, step):
        self.S, self.ops = explore(init, step)
        self.n = len(self.S)
        self.sp = {d: ([[(j, a) for j, a in enumerate(r) if a] for r in P], [[(j, a) for j, a in enumerate(r) if a] for r in Q])
                   for d, (P, Q) in self.ops.items()}
        self.e0 = [Fr(int(i == 0)) for i in range(self.n)] + [Fr(0)] * self.n
        self.memo = {(): self.e0}
        self.c = self.fixed()
        self.y0 = [a - b for a, b in zip(self.e0, self.c)]
        assert sum(self.c[:self.n]) == 1 and all(self.app(d, self.c) == self.c for d in SIZES)
        self.ymemo = {(): self.y0}
        # the operators commute, so an arm only depends on the multiset of its block sizes
        for i in range(2 * self.n):
            u = [Fr(int(i == j)) for j in range(2 * self.n)]
            assert all(self.app(d, self.app(e, u)) == self.app(e, self.app(d, u)) for d in SIZES for e in SIZES)
    def app(self, d, v):
        P, Q = self.sp[d]
        n = self.n
        return [sum(a * v[j] for j, a in r) for r in P] + \
               [sum(a * v[n + j] for j, a in P[i]) + sum(a * v[j] for j, a in Q[i]) for i in range(n)]
    def fixed(self):
        v = [float(a) for a in self.e0]
        F = {d: np.block([[np.array(P, float), np.zeros((self.n,) * 2)], [np.array(Q, float), np.array(P, float)]]) for d, (P, Q) in self.ops.items()}
        for _ in range(200):
            v = F[2] @ v
        for _ in range(3):
            v = F[1] @ F[3] @ v
        for _ in range(200):
            v = F[2] @ v
        return [Fr(float(a)).limit_denominator(5000) for a in v]     # guess, verified exactly by the caller
    def vec(self, D, y=False):
        M = self.ymemo if y else self.memo
        if D not in M:
            M[D] = self.app(D[-1], self.vec(D[:-1], y))
        return M[D]
    def N(self, v):
        return [Fr(0)] * self.n + v[:self.n]

def multisets(r):
    return itertools.combinations_with_replacement(SIZES, r)

def exact_solve(cols, y):
    """Solve sum c_i cols_i = y exactly, pivoting on the columns in the given order; None if inconsistent."""
    M = [[c[i] for c in cols] + [y[i]] for i in range(len(y))]
    n, r, piv = len(cols), 0, []
    for c in range(n):
        if not any(m[-1] for m in M[r:]):
            break                        # the columns used so far already span y
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        iv = M[r][c]
        M[r] = [a / iv for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [a - f * b if b else a for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    return None if any(m[-1] for m in M[r:]) else [M[i][-1] for i in range(r)]

class Body:
    """K = conv(+-G).  G: vectors lam^-r T_D y0 and mult*lam^-r N T_D y0 for r=|D|<=R, pruned."""
    def __init__(self, arm, lam, mult, R):
        self.arm, self.lam = arm, lam
        gens = []
        for r in range(R + 1):
            for D in multisets(r):
                y = [a / lam ** r for a in arm.vec(D, True)]
                gens += [y, [mult * a for a in arm.N(y)]]
        F = np.array([[float(a) for a in g] for g in gens])
        _, s, Vt = np.linalg.svd(F, full_matrices=False)
        self.P = Vt[:(s > 1e-9 * s[0]).sum()].T
        X = F @ self.P
        keep = list(range(len(gens)))
        for i in range(len(gens) - 1, -1, -1):
            J = [j for j in keep if j != i]
            if self.lp(X[J], X[i])[0] <= 0.999:
                keep = J
        self.G, self.X = [gens[i] for i in keep], X[keep]
    @staticmethod
    def lp(X, y):
        A = np.vstack([X, -X]).T
        r = linprog(np.ones(A.shape[1]), A_eq=A, b_eq=y, bounds=(0, None), method='highs')
        if r.status:
            return 99, None
        k = len(X)
        return r.fun, [i for i in range(k) if r.x[i] > 1e-11 or r.x[k + i] > 1e-11]
    def gauge(self, y):
        """Exact upper bound for the gauge of y with respect to K."""
        if not any(y):
            return Fr(0)
        yf = np.array([float(a) for a in y])
        sc = abs(yf).max()
        _, supp = self.lp(self.X, yf / sc @ self.P)
        rest = [i for i in range(len(self.G)) if i not in supp]
        sol = exact_solve([self.G[i] for i in supp + rest], y)   # rest only repairs tiny coefficients the LP dropped
        assert sol is not None, 'support not exact'
        return sum(abs(a) for a in sol)
    def invariance(self):
        """max gauge of T_d g over generators g and d; must be <= 1 (then T_d K is inside K)."""
        return max(self.gauge(self.arm.app(d, g)) for g in self.G for d in SIZES)

def tensor(A, B):
    """W1[i,j,k], Wt[i,j,k]: weight and weight*(t+1) of the event set, arms 1,2 in A, arm 3 in B; '+' leaf at both q's."""
    ix = {k: i for i, k in enumerate(A.S)}
    cost = lambda *l: min(l.count(1), l.count(-1))
    W = np.zeros((2, A.n, A.n, B.n))
    for i, (m1, q1, e1) in enumerate(A.S):
        for j, (m2, q2, e2) in enumerate(A.S):
            for k, (m3, f) in enumerate(B.S):
                t = cost(m1, m2, m3)
                mp = f[join(m1, m2)[0] + 1]
                b = cost(q1, q2, m3) + e1 + e2 - t
                if (b == 2 and mp != -1) or (b == 0 and mp == -1):
                    W[:, i, j, k] += (1, t + 1)
                # event with colours +,-: j-arm carries '-', use the flipped state of arm 2
                t = cost(m1, -m2, m3)
                b = cost(q1, -q2, m3) + e1 + e2 - t
                if b == 0:
                    W[:, i, j, k] += (1, t + 1)
    return W

def bilinear(W, B, V3):
    """for arm-3 vectors V3 (rows) the matrices M with Phi = a1^T M a2, a=(value,derivative)"""
    v, d = V3[:, :B.n], V3[:, B.n:]
    M1 = np.einsum('ijk,rk->rij', W[0], v)
    M0 = np.einsum('ijk,rk->rij', W[0], d) + np.einsum('ijk,rk->rij', W[1], v)
    n = W.shape[1]
    M = np.zeros((len(V3), 2 * n, 2 * n))
    M[:, :n, :n], M[:, :n, n:], M[:, n:, :n] = M0, M1, M1
    return M

A = Arm((0, 1, 0), q_step)
B = Arm((0, (-1, 0, 1)), p_step)

def phi(D1, D2, D3):
    f = lambda v: np.array([float(a) for a in v])
    return float(f(A.vec(tuple(D1))) @ bilinear(tensor(A, B), B, f(B.vec(tuple(D3)))[None])[0] @ f(A.vec(tuple(D2))))

def main(m=20):
    t0 = time.time()
    print('block sizes d>=4 are convex combinations of 1,2,3; weights at infinity', [str(a) for a in check_blocks()])
    verts = []
    for nm, arm, R in (('q-arm', A, 8), ('p-arm', B, 12)):
        K = Body(arm, Fr(23, 25), 4, R)
        inv = K.invariance()
        mu = max(K.gauge(arm.vec(D, True)) for D in multisets(m))
        print(f'{nm}: {arm.n} states, body with 2*{len(K.G)} vertices, invariance {float(inv):.5f} (<=1 needed), '
              f'gauge at {m} blocks {float(mu):.5f}  [{time.time()-t0:.0f}s]', flush=True)
        assert inv <= 1
        fl = lambda v: [float(a) for a in v]
        small = np.array([fl(arm.vec(D)) for r in range(m) for D in multisets(r)])      # row 0 is the empty arm
        c = np.array(fl(arm.c))
        G = np.array([fl(g) for g in K.G]) * float(mu)
        verts.append((small, np.vstack([c + G, c - G]), [D for r in range(m) for D in multisets(r)]))
    (sA, tA, DA), (sB, tB, DB) = verts
    VA, VB = np.vstack([sA, tA]), np.vstack([sB, tB])
    W = tensor(A, B)
    M = bilinear(W, B, VB)
    best = (9, None)
    besttail = 9
    for r in range(len(VB)):
        F = VA @ M[r] @ VA.T
        F[0, 0] = 9                      # two empty arms do not occur
        if r == 0:
            F[0, :] = F[:, 0] = 9
        i, j = np.unravel_index(F.argmin(), F.shape)
        if F[i, j] < best[0]:
            best = (F[i, j], (i, j, r))
        ns = len(sA)
        T = F if r >= len(sB) else np.concatenate([F[ns:].ravel(), F[:ns, ns:].ravel()])
        besttail = min(besttail, T.min())
    i, j, r = best[1]
    name = lambda D, q: D[q] if q < len(D) else 'tail vertex'
    print(f'{len(VA)}^2 x {len(VB)} triples: min Phi = {best[0]:.10f} at', name(DA, i), name(DA, j), name(DB, r))
    print(f'min over triples with at least one tail vertex: {besttail:.6f}')
    size = max(abs(VA).sum(1).max(), abs(VB).sum(1).max())
    err = 60 * 2.3e-16 * 4 * 2 * size ** 3
    print(f'largest 1-norm of a vector {size:.2f}, crude rounding bound {err:.1e}; proof ok: {best[0] > 10 * err}  [{time.time()-t0:.0f}s]')

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20)
