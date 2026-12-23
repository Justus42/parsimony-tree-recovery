"""Exact counterexamples to K (teilbaum-fassung/BERICHT.md). Two methods without common code:
  count   plain enumeration of all 2^n colourings, lengths by Sankoff's algorithm
  blocks  T and S as trees on common blocks, Fitch messages of whole blocks, integer polynomials in z
value = 2^|U| * sum_x pi_C w(x) W(x),  w = [z^k](1+2z)^a z^t(x),  W = s - t,  U = leaves that are averaged out, C = rest."""
import itertools
from fractions import Fraction
from math import comb


def expand(t, blocks):
    return blocks[t] if isinstance(t, int) else (expand(t[0], blocks), expand(t[1], blocks))


def comb_tree(ls):
    return ls[0] if len(ls) == 1 else (ls[0], comb_tree(ls[1:]))


def leaf_trees(sizes, T, S):
    blocks, i = [], 0
    for d in sizes:
        blocks.append(list(range(i, i + d)))
        i += d
    nested = [comb_tree(b) for b in blocks]
    return blocks, expand(T, nested), expand(S, nested), i


def sankoff(t, x):
    """(cost if the root is +, cost if it is -)"""
    if isinstance(t, int):
        return (0, 99) if x[t] else (99, 0)
    (a, b), (c, d) = sankoff(t[0], x), sankoff(t[1], x)
    return min(a, b + 1) + min(c, d + 1), min(b, a + 1) + min(d, c + 1)


def count(sizes, U, T, S, k, a):
    blocks, T, S, n = leaf_trees(sizes, T, S)
    hidden = {l for b in U for l in blocks[b]}
    seen = [l for l in range(n) if l not in hidden]
    w, W, lead = {}, {}, 0
    for x in itertools.product((0, 1), repeat=n):
        t = min(sankoff(T, x))
        d = min(sankoff(S, x)) - t
        c = comb(a, k - t) * 2**(k - t) if t <= k else 0
        key = tuple(x[l] for l in seen)
        w[key] = w.get(key, 0) + c
        W[key] = W.get(key, 0) + d
        lead += c * d
    return sum(v * W[q] for q, v in w.items()), lead


def fitch(t, m):
    if isinstance(t, int):
        return m[t], 0
    (a, p), (b, q) = fitch(t[0], m), fitch(t[1], m)
    s = a + b
    return (s > 0) - (s < 0), p + q + (a * b == -1)


def block_polys(d):
    """colourings of a rooted tree with d leaves: message + (same for -), message 0, by length"""
    p, q = [1], [0]
    for _ in range(d - 1):
        p, q = [x + y for x, y in itertools.zip_longest(p, q, fillvalue=0)], [0] + [2 * x for x in p]
    return p, q


def mul(a, b, top):
    out = [0] * min(top + 1, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:top + 1 - i]):
                out[i + j] += x * y
    return out


def blocks(sizes, U, T, S, k, a):
    polys = [block_polys(d) for d in sizes]
    base = [comb(a, i) * 2**i for i in range(min(a, k) + 1)]
    gf = {}
    for zero in itertools.product((0, 1), repeat=len(sizes)):
        g = base
        for (p, q), z in zip(polys, zero):
            g = mul(g, q if z else p, k)
        gf[zero] = g
    w, W, lead = {}, {}, 0
    for m in itertools.product((1, 0, -1), repeat=len(sizes)):
        t = fitch(T, m)[1]
        d = fitch(S, m)[1] - t
        g = gf[tuple(x == 0 for x in m)]
        c = g[k - t] if 0 <= k - t < len(g) else 0
        key = tuple(x for i, x in enumerate(m) if i not in U)
        prob = 1
        for i in U:
            prob *= sum(polys[i][m[i] == 0])
        w[key] = w.get(key, 0) + c
        W[key] = W.get(key, 0) + prob * d
        lead += c * d
    return sum(v * W[q] for q, v in w.items()), lead


HITS = {
    "A: n=10, five cherries, U = one cherry": ([2] * 5, [0], (0, ((4, 3), (1, 2))), (0, (2, (4, (1, 3)))), 3, 1),
    "B: n=15, seven cherries and a leaf, U = the leaf, one NNI": (
        [1] + [2] * 7, [0], (0, (1, (2, (3, (4, (5, (6, 7))))))), (0, (1, (2, (3, (4, (6, (5, 7))))))), 4, 0),
    "C: n=15, six cherries and a triple, U = the triple": (
        [3] + [2] * 6, [0], (0, ((((3, (1, 4)), 5), 6), 2)), (0, ((6, (((4, 3), 1), 5)), 2)), 4, 0),
}


def two_hidden_blocks():
    """single NNI, U = two of the four blocks (the case that nni.cpp leaves out)"""
    T, S = ((0, 1), (2, 3)), ((0, 2), (1, 3))
    for n, k, a in ((10, 3, 1), (12, 3, 0), (13, 4, 1), (15, 4, 0), (18, 5, 0), (21, 6, 0)):
        worst, cases = None, 0
        for d in itertools.product(range(1, n), repeat=3):
            if sum(d) < n and d[0] <= d[1]:
                sizes = [*d, n - sum(d)]
                v, lead = blocks(sizes, [0, 1], T, S, k, a)
                r = Fraction(v, 2**(d[0] + d[1]) * lead)
                cases += 1
                if worst is None or r < worst[0]:
                    worst = r, sizes
        print(f"U = two blocks, n={n} k={k} a={a}: {cases} cases, smallest K/lead {float(worst[0]):.4f} at sizes {worst[1]}")
        assert worst[0] > 0


def main():
    for name, (sizes, U, T, S, k, a) in HITS.items():
        n = sum(sizes)
        assert n + 2 * a >= 3 * k + 3
        b = blocks(sizes, U, T, S, k, a)
        c = count(sizes, U, T, S, k, a)
        u = sum(sizes[i] for i in U)
        assert b == c and b[0] < 0 < b[1]
        print(f"{name}\n  k={k} a={a}, n+2a={n + 2 * a}, 3k+3={3 * k + 3}\n  T={T}\n  S={S}\n"
              f"  K value = {Fraction(b[0], 2**u)}, lead = {b[1]} (both methods agree)")
    sizes, U, T, S, _, _ = HITS["A: n=10, five cherries, U = one cherry"]
    bad = [k for k in range(3, 41) if blocks(sizes, U, T, S, k, max(0, (3 * k + 3 - 10 + 1) // 2))[0] < 0]
    print("pair A with the smallest a: K < 0 for k =", bad)
    edge = [k for k in range(3, 41) if (3 * k + 3 - 10) % 2 == 0]
    print("  k in 3..40 with n+2a = 3k+3 exactly:", edge, "; all of them negative:", set(edge) <= set(bad))
    two_hidden_blocks()


if __name__ == "__main__":
    main()
