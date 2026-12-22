"""Claim 2: neighbour trees up to n = 60, without assuming the polynomial formula.

F[m][s] counts the characters on a rooted subtree with m leaves by number of
changes (exponent) and Fitch set s in {0}, {1}, {0,1}. It is computed for EVERY
split m = i + (m-i); all splits agree, so by induction F depends on m only and
not on the shape. The four subtrees around an edge are then combined exactly.
"""
import sys
from itertools import product
from formula import mul, predicted

N = int(sys.argv[1]) if len(sys.argv) > 1 else 60


def fitch(a, b):
    return (a & b, 0) if a & b else (a | b, 1)


def add(p, q, shift=0):
    p.extend([0] * (len(q) + shift - len(p)))
    for i, c in enumerate(q):
        p[i + shift] += c


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


F = {1: {1: [1], 2: [1], 3: []}}
for m in range(2, N - 2):
    for i in range(1, m // 2 + 1):
        G = {1: [], 2: [], 3: []}
        for a, b in product((1, 2, 3), repeat=2):
            if F[i][a] and F[m - i][b]:
                s, c = fitch(a, b)
                add(G[s], mul(F[i][a], F[m - i][b]), c)
        G = {s: trim(p) for s, p in G.items()}
        assert F.setdefault(m, G) == G, "depends on shape"
print(f"state counts independent of the subtree shape for all sizes up to {N - 3}")

# State patterns on which T = ab|cd and T' = ac|bd differ.
PATTERNS = []
for a, b, c, d in product((1, 2, 3), repeat=4):
    def cost(p, q, r, s):
        x, i = fitch(p, q)
        y, j = fitch(r, s)
        return i + j + fitch(x, y)[1]
    l, l2 = cost(a, b, c, d), cost(a, c, b, d)
    if l != l2:
        PATTERNS.append((a, b, c, d, l, l2 - l))
print(f"{len(PATTERNS)} of 81 state patterns distinguish T from T'")

pair = {}
def pp(m, s, n, t):
    key = (m, s, n, t)
    if key not in pair:
        pair[key] = mul(F[m][s], F[n][t]) if F[m][s] and F[n][t] else []
    return pair[key]


patterns = formula_checks = inside = 0
violations = []
sharp = {}       # n -> number of size patterns failing at floor((n-3)/3)+1
for n in range(4, N + 1):
    kmax = (n - 3) // 3
    for a in range(1, n // 4 + 1):
        for b in range(a, (n - a) // 3 + 1):
            for c in range(b, (n - a - b) // 2 + 1):
                d = n - a - b - c
                patterns += 1
                # All three ways to pair the four sizes to a tree T. The result
                # must not depend on it; checked for n <= 24.
                orders = [(a, b, c, d)]
                if n <= 24:
                    orders += [(a, c, b, d), (a, d, b, c), (a, c, d, b), (a, b, d, c), (a, d, c, b)]
                first = None
                for w, x, y, z in orders:
                    D = []
                    for s1, s2, s3, s4, l, delta in PATTERNS:
                        u, v = pp(w, s1, x, s2), pp(y, s3, z, s4)
                        if u and v:
                            add(D, [delta * e for e in mul(u, v)], l)
                    trim(D)
                    first = first or D
                    assert D == first
                D = first + [0] * (n + 2 - len(first))
                for k in range(1, n // 2 + 1):
                    formula_checks += 1
                    assert D[k] == predicted((a, b, c, d), k), (a, b, c, d, k)
                    if k <= kmax:
                        inside += 1
                        if D[k] <= 0:
                            violations.append((a, b, c, d, k, D[k]))
                if n >= 6:
                    # A_k(T) is nonempty exactly for k <= n/2
                    assert kmax + 1 <= n // 2
                    sharp.setdefault(n, [0, 0, None])
                    sharp[n][0] += D[kmax + 1] < 0
                    sharp[n][1] += D[kmax + 1] == 0
                    if D[kmax + 1] <= 0:
                        sharp[n][2] = (a, b, c, d)
print(f"n = 4..{N}: {patterns} size patterns, formula = exact count in {formula_checks} (pattern, k) cases")
print(f"inside k <= (n-3)/3: {inside} cases, T not strictly better: {len(violations)}", violations[:5])
print("at k = floor((n-3)/3)+1: n: (neighbour strictly better, tie, example)")
for n, v in sharp.items():
    print(f"  {n}: {v[0]}, {v[1]}, {v[2]}")
print("n without any failing pattern there:", [n for n, v in sharp.items() if v[0] + v[1] == 0])
print("n with ties only:", [n for n, v in sharp.items() if v[0] == 0 and v[1]])
