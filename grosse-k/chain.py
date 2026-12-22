"""Exact joint distribution of (l(f,T), l(f,S)) for very large tree pairs made of gadgets.

A gadget is a pair (g, h) of rooted binary trees on the same leaves 0..q-1. T is the caterpillar
(((g1,g2),g3),...) of M copies of g on disjoint leaf sets, S the same with h. The pair of Fitch
sets (of T, of S) at the root of the first i gadgets has 9 states; joining the next gadget is a
finite recursion. H[t][s] = number of characters with t changes on T and s on S, as exact
integers: polynomials in two variables are packed into one long integer.
"""
from itertools import product


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def fitch(t, x):
    """(Fitch set, changes) of a rooted tree, sets coded 1, 2, 3."""
    if isinstance(t, int):
        return 1 << x[t], 0
    (a, c), (b, d) = fitch(t[0], x), fitch(t[1], x)
    return (a & b, c + d) if a & b else (3, c + d + 1)


def gadget_table(g, h):
    q = len(leaves(g))
    assert sorted(leaves(g)) == sorted(leaves(h)) == list(range(q))
    out = {}
    for x in product((0, 1), repeat=q):
        (a, c), (b, d) = fitch(g, x), fitch(h, x)
        key = (a, b, c, d)
        out[key] = out.get(key, 0) + 1
    return out


def joint(gadgets):
    """H as dict (t, s) -> count for the chain of the given (g, h) pairs."""
    n = sum(len(leaves(g)) for g, _ in gadgets)
    bits = n + 1
    width = n // 2 + 2                       # exponents of T and S are below this
    zt, zs = bits * width, bits              # shifts for one change on T, on S
    tables = {}
    acc = None
    for gh in gadgets:
        tab = tables.setdefault(gh, gadget_table(*gh))
        if acc is None:
            acc = {}
            for (a, b, c, d), m in tab.items():
                acc[a, b] = acc.get((a, b), 0) + (m << (c * zt + d * zs))
            continue
        new = {}
        for (a, b, c, d), m in tab.items():
            for (p, q), v in acc.items():
                i, j = a & p, b & q
                key = (i or 3, j or 3)
                new[key] = new.get(key, 0) + ((v * m) << ((c + (not i)) * zt + (d + (not j)) * zs))
        acc = new
    total = sum(acc.values())
    raw = total.to_bytes((total.bit_length() + 7) // 8 + 1, "little")
    H = {}
    mask = (1 << bits) - 1
    for t in range(width):
        lo = t * zt
        chunk = int.from_bytes(raw[lo // 8:(lo + zt) // 8 + 2], "little") >> (lo % 8)
        for s in range(width):
            v = chunk >> (s * bits) & mask
            if v:
                H[t, s] = v
    assert sum(H.values()) == 1 << n
    return n, H


def pcn(H, k):
    """P_k, c_(k-1), N_k as in schranke-5k/BEWEIS.md, section 4, and |A_k|."""
    P = sum(v * (s - k) for (t, s), v in H.items() if t == k and s > k)
    N = sum(v * (k - s) for (t, s), v in H.items() if t == k and s < k)
    c = sum(v for (t, s), v in H.items() if t <= k - 1 and s >= k)
    c2 = sum(v for (t, s), v in H.items() if t >= k and s <= k - 1)
    assert c == c2
    return P, c, N, sum(v for (t, s), v in H.items() if t == k)


def assemble(gadgets):
    """The two trees as nested tuples with leaves 0..n-1."""
    def shift(t, o):
        return t + o if isinstance(t, int) else (shift(t[0], o), shift(t[1], o))
    T = S = None
    o = 0
    for g, h in gadgets:
        a, b = shift(g, o), shift(h, o)
        T, S = (a, b) if T is None else ((T, a), (S, b))
        o += len(leaves(g))
    return T, S
