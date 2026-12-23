"""Do weaker versions of N survive on the hits? Floating point, balanced NNI pairs a = c = cherry.
1. last zero of F on (0,1): from which r on is F positive?
2. separate noise rates for the four blocks: is there a monotone path from (0,0,0,0) to (1,1,1,1) on a grid?"""
import itertools

import numpy as np

MT = [[0, 0, 1], [0, 1, 2], [1, 2, 2]]          # message index 0,1,2 = +1,0,-1


class Pair:
    def __init__(self, n, k):
        lo, hi = 1e-9, 50.
        for _ in range(200):
            z = (lo + hi) / 2
            s = np.sqrt(1 + 8 * z)
            lo, hi = (z, hi) if (s - 1) / (2 * s) * n < k else (lo, z)
        M = 2 * int(6 * np.sqrt(2 * n / 27)) + 20
        self.z = lo * np.exp(2j * np.pi * np.arange(M // 2 + 1) / M)
        self.rho = (1 + np.sqrt(1 + 8 * self.z)) / 2
        lw = n * np.log(self.rho) - k * np.log(self.z / lo)
        self.w = np.exp(lw - lw[0].real)
        self.w[1:-1] *= 2
        self.n = n

    def join(self, A, B):
        P = np.zeros_like(A)
        for a, b, a2, b2 in itertools.product(range(3), repeat=4):
            P[MT[a][b], MT[a2][b2]] += (self.z if abs(a - b) == 2 else 1) * A[a, a2] * B[b, b2]
        return P

    def block(self, m, r):
        """message pairs of a balanced block; index [message x][message x'][r][z]"""
        r = np.asarray(r, float)[:, None]
        leaf = np.zeros((3, 3, len(r), len(self.z)), complex)
        leaf[0, 0] = leaf[2, 2] = (1 + r) / 2 / self.rho
        leaf[0, 2] = leaf[2, 0] = (1 - r) / 2 / self.rho
        memo = {1: leaf}

        def rec(m):
            if m not in memo:
                memo[m] = self.join(rec(m // 2), rec(m - m // 2))
            return memo[m]
        return rec(m)

    def F(self, A, B, C, D):
        """T = ((a,b),(c,d)), S = ((a,c),(b,d))"""
        def side(P, Q):
            X = np.zeros((3, 3, 3) + P.shape[2:], complex)
            for a, b, a2, b2 in itertools.product(range(3), repeat=4):
                X[MT[a][b], a2, b2] += (self.z if abs(a - b) == 2 else 1) * P[a, a2] * Q[b, b2]
            return X

        def quartet(p, q, u, v):
            return (abs(p - q) == 2) + (abs(u - v) == 2) + (abs(MT[p][q] - MT[u][v]) == 2)
        X, Y = side(A, B), side(C, D)
        out = 0
        for a, b, c, d in itertools.product(range(3), repeat=4):
            dw = quartet(a, c, b, d) - quartet(a, b, c, d)
            if dw:
                for m, o in itertools.product(range(3), repeat=2):
                    out = out + dw * (X[m, a, b] * Y[o, c, d] * (self.z if abs(m - o) == 2 else 1) * self.w).real.sum(-1)
        return out


def main():
    print("1. common noise: F(r)/F(1)")
    r = np.linspace(0, 1, 201)
    for k in (12, 30, 100, 300, 1000, 3000):
        n = 3 * k + 3
        P = Pair(n, k)
        b = (n - 4) // 2
        a = P.block(2, r)
        F = P.F(a, P.block(b, r), a, P.block(n - 4 - b, r))
        F /= F[-1]
        neg = r[F < -1e-12]
        up = r[1:][np.diff(F) < -1e-12]
        print(f"  k={k} n={n}: min {F.min():+.4f} at r={r[F.argmin()]:.3f}, negative up to r={neg.max() if len(neg) else 0:.3f}, "
              f"falling up to r={up.max() if len(up) else 0:.3f}, max is F(1): {F.argmax() == 200}")
    print("2. separate rates for a, b, c, d on the grid 0, 1/6, .., 1")
    g = np.linspace(0, 1, 7)
    grid = np.array(list(itertools.product(range(7), repeat=4)))
    for k in (10, 30, 100, 300):
        n = 3 * k + 3
        P = Pair(n, k)
        b = (n - 4) // 2
        sizes = (2, b, 2, n - 4 - b)
        bl = [P.block(m, g) for m in sizes]
        val = np.concatenate([P.F(*[bl[i][:, :, part[:, i]] for i in range(4)]) for part in np.array_split(grid, 60)])
        val = val.reshape(7, 7, 7, 7) / val[-1]
        # best[x] = largest possible value of the smallest step on a coordinate path 0 -> x
        best = np.full((7,) * 4, -np.inf)
        best[0, 0, 0, 0] = np.inf
        for x in map(tuple, grid):
            for i in range(4):
                if x[i]:
                    y = x[:i] + (x[i] - 1,) + x[i + 1:]
                    best[x] = max(best[x], min(best[y], val[x] - val[y]))
        print(f"  k={k} n={n}: best path has smallest step {best[-1, -1, -1, -1]:+.2e} (in units of F(1))")


if __name__ == "__main__":
    main()
