"""Linear conditions for one free variable, computed exactly from binomial coefficients, rounded to double at the very end.

f(t) = X_t f1 + Y_t f0, f0 and f1 with L coefficients.  Wanted: [z^k] f(t) > 0 for k >= 1, N + t >= 3k + 3.
Rows: t = 0, 1 all k; n = 3k + 3 single k < N; from k = N on the forward differences of
    p(k) = [z^k]f(3k+3-N) * 2^(L-k) * k! (k+3-N+2L)! / (2k+2-N)!      (a polynomial of degree <= 2L + 1),
evaluated here as an exact quotient, no closed form used.  Row layout: weights of f0, then of f1, scaled to largest entry 1.
usage: weights.py Nmax Lmax out.bin [exact.pickle]
"""
import struct
import sys
from fractions import Fraction
from math import comb, factorial
from multiprocessing import Pool


def X(t, j):                      # characters with message a on t+1 leaves, j changes; X_0 = 0 continues the recursion backwards
    return comb(t - 1 - j, j) << j if 0 <= 2 * j <= t - 1 else 0


def Y(t, j):
    if t == 0:
        return int(j == 0)
    return 2 * X(t - 1, j - 1) if j >= 1 else 0


def row(k, t, L):
    return [Y(t, k - i) for i in range(L)] + [X(t, k - i) for i in range(L)]


def scaled(k, N, L):
    num, den = factorial(k) * factorial(k + 3 - N + 2 * L) << L, factorial(2 * k + 2 - N) << k
    out = []
    for x in row(k, 3 * k + 3 - N, L):
        q, r = divmod(x * num, den)
        assert r == 0
        out.append(q)
    return out


def exact_rows(N, L):
    rows = [row(k, t, L) for t in (0, 1) for k in range(1, N) if 3 * k + 3 <= N + t]
    k0 = max(N, 1)
    rows += [row(k, 3 * k + 3 - N, L) for k in range(1, k0) if 3 * k + 3 - N >= 2]
    p = [scaled(k, N, L) for k in range(k0, k0 + 2 * L + 4)]
    diffs = []
    while p:
        diffs.append(p[0])
        p = [[b - a for a, b in zip(u, v)] for u, v in zip(p, p[1:])]
    assert not any(diffs[2 * L + 2]) and not any(diffs[2 * L + 3])          # degree <= 2L + 1
    top = diffs[2 * L + 1]
    assert min(top) == max(top) > 0                                         # last difference = constant * (f0(1) + f1(1))
    return rows + diffs[:2 * L + 1]


def job(a):
    N, L = a
    out, tiny = [], 1.0
    for r in exact_rows(N, L):
        big = max(map(abs, r))
        d = [float(Fraction(x, big)) if big else 0.0 for x in r]
        tiny = min([tiny] + [abs(x) for x in d if x])
        assert all((x == 0) == (y == 0) for x, y in zip(r, d))
        out.append(d)
    return struct.pack("iii", N, L, len(out)) + b"".join(struct.pack(f"{2 * L}d", *r) for r in out), tiny


if __name__ == "__main__":
    jobs = [(N, L) for N in range(3, int(sys.argv[1]) + 1) for L in range(4, int(sys.argv[2]) + 1, 4)]
    jobs.sort(key=lambda a: -a[1])
    with Pool() as pool, open(sys.argv[3], "wb") as f:
        tiny = 1.0
        for b, t in pool.imap(job, jobs, chunksize=4):
            f.write(b)
            tiny = min(tiny, t)
    print(f"{len(jobs)} tables, smallest nonzero weight {tiny:.1e}")
