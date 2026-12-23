"""Second way, exact: Delta for a pair of trees given by insertion digits or as nested tuples, and P* with integers.

Counts every character with Sankoff's algorithm (min-plus costs), no Fitch sets, no bit tricks, no floating point.
Usage: python3 exact.py flags FILE        re-check all lines 'FLAG T ... S ...' of exhaust
       python3 exact.py pair "T digits" "S digits"
"""
import sys
from fractions import Fraction
from itertools import product
from math import comb


def tree_from_digits(d):
    """Insertion digits -> nested tuple, rooted next to leaf 0."""
    n = len(d) + 2
    kids, par, top = {}, {1: 0}, 1
    for i in range(2, n):
        e = d[i - 2]
        c = e + 1 if e < i - 1 else n + 2 + (e - (i - 1))
        p, g = n + i, par[c]
        kids[p] = [c, i]
        par[c] = par[i] = p
        par[p] = g
        if g == 0:
            top = p
        else:
            kids[g][kids[g].index(c)] = p

    def rec(v):
        return v if v < n else (rec(kids[v][0]), rec(kids[v][1]))
    return (0, rec(top))


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def score(t, x):
    def rec(v):
        if isinstance(v, int):
            return (0, 99) if x[v] == 0 else (99, 0)
        (a, b), (c, d) = rec(v[0]), rec(v[1])
        return min(a, b + 1) + min(c, d + 1), min(b, a + 1) + min(d, c + 1)
    return min(rec(t))


def delta(T, S):
    n = len(leaves(T))
    d = [0] * (n // 2 + 1)
    for x in product((0, 1), repeat=n - 1):
        x = (0,) + x
        t = score(T, x)
        d[t] += 2 * (score(S, x) - t)
    return d


def value(d, a, k):
    return sum(d[j] * 2 ** (k - j) * comb(a, k - j) for j in range(min(k, len(d) - 1) + 1))


def excess(d, n):
    h1 = -sum(j * x for j, x in enumerate(d))
    dh = -Fraction(sum(j * (j - 1) * x for j, x in enumerate(d)), 2)
    return dh / h1 - Fraction(n - 5, 3)


def falling(x, m):
    r = 1
    for i in range(m):
        r *= x - i
    return r


def pstar(d, n, slack=0, amax=400):
    """List of violations (a, k, value) of [z^k](1+2z)^a Delta > 0 for n + 2a >= 3k + 3 - slack, and a proof flag.

    All (a, k) with a <= amax are evaluated. Beyond that, for the two smallest slacks, positivity follows from a
    polynomial in b whose value and forward differences at the end of the evaluated range are checked."""
    L = n // 2
    bad = []
    for a in range(amax + 1):
        kmax = (n + 2 * a - 3 + slack) // 3
        for k in range(max(1, kmax - 2) if a else 1, kmax + 1):
            v = value(d, a, k)
            if v <= 0:
                bad.append((a, k, v))
    proof = True
    for s in (0, 1):
        ks = [k for k in range(1, 3 * n + 6) if 3 * k + 3 - slack + s - n >= 2 * (amax - 5) and (3 * k + 3 - slack + s - n) % 2 == 0]
        k0 = ks[0] if ks else next(k for k in range(1, 10 ** 6) if 3 * k + 3 - slack + s - n >= 2 * (amax - 5) and (3 * k + 3 - slack + s - n) % 2 == 0)
        a0 = (3 * k0 + 3 - slack + s - n) // 2
        assert a0 <= amax
        seq = []
        for b in range(L + 1):
            a, k = a0 + 3 * b, k0 + 2 * b
            seq.append(sum(2 ** (L - j) * falling(k, j) * falling(a - k + L, L - j) * d[j] for j in range(L + 1)))
        ok = seq[0] > 0
        while len(seq) > 1:
            seq = [y - x for x, y in zip(seq, seq[1:])]
            ok = ok and seq[0] >= 0
        proof = proof and ok
    return bad, proof


if __name__ == "__main__":
    if sys.argv[1] == "flags":
        seen, count = {}, 0
        for line in open(sys.argv[2]):
            if line.startswith("FLAG"):
                count += 1
                a, b = line[6:].split(" S")
                T, S = (tree_from_digits(list(map(int, s.split()))) for s in (a, b))
                n = len(leaves(T))
                d = delta(T, S)
                key = tuple(d)
                if key not in seen:
                    seen[key] = [0, T, S, pstar(d, n)]
                seen[key][0] += 1
        print("flagged", count, "different Delta", len(seen))
        for d, (c, T, S, (bad, proof)) in seen.items():
            print(c, "pairs, Delta", list(d), "violations", bad[:5], "proved beyond" if proof else "not proved beyond", "T", T, "S", S)
    else:
        T, S = (tree_from_digits(list(map(int, s.split()))) for s in sys.argv[2:4])
        n = len(leaves(T))
        d = delta(T, S)
        print("T", T, "\nS", S, "\nDelta", d, "excess", excess(d, n), "violations, proof", pstar(d, n))
