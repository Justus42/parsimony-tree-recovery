"""Exact tests on all pairs with 6 to 10 leaves, from the output of enumerate.cpp.

Usage: python3 small_pairs.py n R<n>.txt
Real-rootedness (sympy, Sturm) is tested up to n = 9 only.
"""
import sys
from collections import Counter
from fractions import Fraction

from core import u_power

KMAX = 40


def main():
    n = int(sys.argv[1])
    vectors = {}
    for line in open(sys.argv[2]):
        numbers, T, S = line.split("|")
        r = tuple(map(int, numbers.split()))
        if any(r):
            vectors.setdefault(r, (T.strip(), S.strip()))
    columns = [[u_power(3 * j + 8 - n, K - j) if K >= j else Fraction(0) for j in range(n // 2)] for K in range(KMAX + 1)]
    norms = {e: [u_power(e, K) for K in range(KMAX + 1)] for e in (1, 4, n - 3, n - 2)}
    # common denominators, so that the comparisons below use integers only
    den = [1] * (KMAX + 1)
    for K in range(KMAX + 1):
        for c in columns[K]:
            den[K] = max(den[K], c.denominator) if den[K] % c.denominator == 0 or c.denominator % den[K] == 0 else den[K] * c.denominator
    integer = [[int(c * den[K]) for c in columns[K]] for K in range(KMAX + 1)]
    scaled = {e: [b * den[K] for K, b in enumerate(norms[e])] for e in norms}
    bad, first = Counter(), {}

    def note(name, r):
        bad[name] += 1
        first.setdefault(name, r)

    for r in vectors:
        f = [sum(a * x for a, x in zip(row, r)) for row in integer]
        if min(f) <= 0:
            note("P+", r)
        for e, b in scaled.items():
            up = [f[K + 1] * b[K] > f[K] * b[K + 1] for K in range(KMAX)]
            if any(up):
                note(f"nonincreasing, e = n{e - n}" if e > n - 4 else f"nonincreasing, e = {e}", r)
            if e in (1, 4):
                down = [f[K + 1] * b[K] < f[K] * b[K + 1] for K in range(KMAX)]
                lowest = next((K for K in range(KMAX) if down[K]), KMAX)
                if any(up[lowest:]):
                    note(f"unimodal, e = {e}", r)
        if any((j + 1) * r[j + 1] > 2 * (n - 5 - j) * r[j] for j in range(len(r) - 1)):
            note("R", r)
        if any(r[j] ** 2 < r[j - 1] * r[j + 1] for j in range(1, len(r) - 1)):
            note("log-concave", r)
        if n <= 9:
            from sympy import Poly, symbols
            p = Poly(list(reversed(r)), symbols("z"))
            if p.count_roots() < p.degree() and sum(m * q.count_roots() for q, m in p.sqf_list()[1]) < p.degree():
                note("only real roots", r)
    print(f"n = {n}: {len(vectors)} different r, K <= {KMAX}. Violations:")
    for name in ("P+", f"nonincreasing, e = n-2", "nonincreasing, e = n-3", "R", "log-concave", "unimodal, e = 1", "unimodal, e = 4", "only real roots"):
        if name == "only real roots" and n > 9:
            continue
        print(f"  {name}: {bad[name]}" + (f"   first: r = {first[name]}, T, S = {vectors[first[name]]}" if bad[name] else ""))


main()
