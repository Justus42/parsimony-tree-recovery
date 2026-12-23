"""Sign of C_2 for very large balanced NNI pairs, floating point (contour integral for [z^k]).
T = ((a,b),(c,d)), S = ((a,c),(b,d)), a = c = cherry, b and d balanced with (n-4)/2 leaves each.
Prints C_2 / (sum of the absolute values of its four parts)."""
import numpy as np


def c2(n, k):
    lo, hi = 1e-9, 50.
    for _ in range(200):                       # saddle point: mean length = k
        z = (lo + hi) / 2
        s = np.sqrt(1 + 8 * z)
        lo, hi = (z, hi) if (s - 1) / (2 * s) * n < k else (lo, z)
    M = 2 * int(6 * np.sqrt(2 * n / 27)) + 40
    z = lo * np.exp(2j * np.pi * np.arange(M // 2 + 1) / M)
    s = np.sqrt(1 + 8 * z)
    rho = (1 + s) / 2
    q = (1 - rho) / rho
    G = lambda m: rho / s * (1 - q**(m + 1))   # g_m / rho^m
    f = lambda m: 2 / 3 + (-.5)**m / 3
    logw = (n - 2) * np.log(rho) - k * np.log(z / lo)
    w = np.exp(logw - logw[0].real) * (1 - z)
    w[1:] *= 2
    if M % 2 == 0:
        w[-1] /= 2
    memo = {1: np.ones_like(z)}

    def V(m):
        if m not in memo:
            a, b = m // 2, m - m // 2
            memo[m] = V(a) * f(b) * G(b) + V(b) * f(a) * G(a)
        return memo[m]

    b = (n - 4) // 2
    d = n - 4 - b
    co = lambda x: (x * w).real.sum()
    parts = [co(V(2) * V(b) * G(2 + d)) * (f(2 + d) - f(2) * f(d)), co(V(2) * V(d) * G(2 + b)) * (f(2 + b) - f(2) * f(b)),
             co(V(2) * V(2) * G(b) * G(d)) * (f(b) * f(d) - f(b + d)), co(V(b) * V(d) * G(2)**2) * (f(2)**2 - f(4))]
    return sum(parts) / sum(map(abs, parts))


if __name__ == "__main__":
    print("edge n = 3k+3")
    for k in (10, 30, 100, 300, 1000, 10**4, 10**5, 10**6):
        print(f"  k={k}: {c2(3 * k + 3, k):+.4f}")
    print("largest n (found) with C_2 < 0")
    for k in (30, 100, 300, 509, 1000, 3000, 10**4, 10**5, 10**6):
        lo, hi = 3 * k + 3, 4 * k + 3
        while hi - lo > 1:
            m = (lo + hi) // 2
            lo, hi = (m, hi) if c2(m, k) < 0 else (lo, m)
        print(f"  k={k}: n = {lo} = 3k + {lo - 3 * k}, n/k = {lo / k:.4f}, value {c2(lo, k):+.4f}, next {c2(lo + 1, k):+.4f}")
    for a, b in ((31, 10), (13, 4), (7, 2)):
        print(f"n = {a / b}k")
        for e in range(8, 26):
            n = 2**(e + 1) + 4
            v = c2(n, n * b // a)
            if v < 0 or e % 4 == 0:
                print(f"  n={n} k={n * b // a}: {v:+.4f}")
            if v < 0:
                break
