"""J* (q = 2, range n+2a >= 3k+3) and M* (q = 1, n+2a >= 3k+2) for the polynomials printed by step.cpp, exact, for ALL k.

Only the smallest a for each k is needed: V(k,a+1) = V(k,a) + 2 V(k-1,a) with V(k,a) = [z^k](1+2z)^a P, both in range.
k < K0 one by one. For k >= K0 put k = k0 + 2b, a = a0 + 3b; then k!(a-k+L)! 2^(L-k)/a! * V is the polynomial in b
  sum_i P_i 2^(L-i) k(k-1)..(k-i+1) (a-k+i+1)..(a-k+L),   and all its coefficients (in b, k0 = K0 or K0+1) must be >= 0.
Usage: python3 check_step.py q file...     (also prints the controls outside the range, k <= 30)
"""
import sys
from collections import Counter
from functools import lru_cache
from math import comb

K0 = 60


def least(n, k, c):
    return max(0, -((n - 3 * k - c) // 2))


def pmul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c


@lru_cache(None)
def heads(n, L, c, kmax):
    out = []
    for k in range(1, kmax + 1):
        a = least(n, k, c)
        out.append([comb(a, k - i) << (k - i) if i <= k else 0 for i in range(L + 1)])
    return out


@lru_cache(None)
def tails(n, L, c, start):
    res = []
    for k0 in (start, start + 1):
        a0 = least(n, k0, c)
        assert a0 >= k0 >= L and 3 * k0 + c > n
        rows = []
        for i in range(L + 1):
            p = [2 ** (L - i)]
            for m in range(i):
                p = pmul(p, [k0 - m, 2])
            for m in range(i + 1, L + 1):
                p = pmul(p, [a0 - k0 + m, 1])
            rows.append(p)
        res.append(rows)
    return res


def bad_heads(n, P, c, kmax):
    return [k for k, row in enumerate(heads(n, len(P) - 1, c, kmax), 1) if sum(x * y for x, y in zip(row, P)) < 0]


def tail_ok(n, P, c):
    for start in (K0, 4 * K0):
        if all(min(sum(p * r[j] for p, r in zip(P, rows)) for j in range(len(P))) >= 0 for rows in tails(n, len(P) - 1, c, start)):
            return start
    return None


q = int(sys.argv[1])
c0 = {2: 3, 1: 2}[q]
name = {2: "J*", 1: "M*"}[q]
for f in sys.argv[2:]:
    cases, bad, und, late, ctrl, n_seen, zero, first = 0, 0, 0, 0, Counter(), set(), 0, None
    for line in open(f):
        mult, vec = line.split("|")
        n, *P = map(int, vec.split())
        mult = int(mult)
        n_seen.add(n)
        cases += mult
        if not any(P):
            zero += mult
            continue
        s = tail_ok(n, P, c0)
        und += (s is None) * mult
        late += (s == 4 * K0) * mult
        b = bad_heads(n, P, c0, s or 4 * K0)
        if b:
            bad += mult
            first = first or (n, P, b[:3])
        for d in (1, 2, 3):
            ctrl[c0 - d] += mult * len(bad_heads(n, P, c0 - d, 30))
    print(f"{name} {f.split('/')[-1]}: n = {min(n_seen)}..{max(n_seen)}, {cases} cases ({zero} with P = 0), violated in {bad}, tail undecided {und}, late tail {late};"
          f" outside the range, violations (case, k <= 30): " + ", ".join(f"n+2a >= 3k+{c}: {v}" for c, v in sorted(ctrl.items(), reverse=True)), first or "")
