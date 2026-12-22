"""Second, separately written count for chain pairs: gadget costs from the definition (minimum over
all colourings of the inner nodes, no Fitch sets), chain processed from the other end, arithmetic
modulo primes with Chinese remaindering, compared with chain.py. No code shared with chain.py."""
from itertools import product
import numpy as np


def costs(tree, x):
    """(cost with root 0, cost with root 1) by trying every colouring of the inner nodes."""
    inner, edges = [], []

    def walk(t):
        if isinstance(t, int):
            return ("leaf", t)
        me = ("in", len(inner))
        inner.append(me)
        for c in t:
            edges.append((me, walk(c)))
        return me
    root = walk(tree)
    best = [10**6, 10**6]
    for col in product((0, 1), repeat=len(inner)):
        colour = lambda v: x[v[1]] if v[0] == "leaf" else col[v[1]]
        best[colour(root)] = min(best[colour(root)], sum(colour(a) != colour(b) for a, b in edges))
    return best


def primes(count):
    out, p = [], 2**31 - 1
    while len(out) < count:
        if all(p % q for q in range(3, 46342, 2)):
            out.append(p)
        p -= 2
    return out


def pcn(gadgets, k):
    """gadgets: list of (g, h, q). Returns (P_k, c_(k-1), N_k)."""
    n = sum(q for _, _, q in gadgets)
    dim = n // 2 + 3
    tabs = {}
    for g, h, q in gadgets:
        if (g, h) in tabs:
            continue
        tab = {}
        for x in product((0, 1), repeat=q):
            key = tuple(costs(g, x) + costs(h, x))
            tab[key] = tab.get(key, 0) + 1
        tabs[g, h] = tab
    clip = lambda a, b: (min(a, b + 1), min(b, a + 1))          # cost seen from the parent node
    residues = []
    ps = primes(n // 30 + 2)
    for p in ps:
        acc = None                                               # (dT, dS) -> array[min cost T][min cost S]
        for g, h, q in reversed(gadgets):
            new = {}
            for (a0, a1, b0, b1), m in tabs[g, h].items():
                (a0, a1), (b0, b1) = clip(a0, a1), clip(b0, b1)
                for (dt, ds), arr in ([((None, None), None)] if acc is None else acc.items()):
                    if arr is None:
                        x0, x1, y0, y1 = a0, a1, b0, b1
                    else:                                        # stored: costs (0, dt) or (-dt, 0) plus minimum
                        x0, x1 = a0 + max(-dt, 0), a1 + max(dt, 0)
                        y0, y1 = b0 + max(-ds, 0), b1 + max(ds, 0)
                    (x0, x1), (y0, y1) = clip(x0, x1), clip(y0, y1)
                    i, j = min(x0, x1), min(y0, y1)
                    tgt = new.setdefault((x1 - x0, y1 - y0), np.zeros((dim, dim), np.int64))
                    if arr is None:
                        tgt[i, j] = (tgt[i, j] + m) % p
                    else:
                        tgt[i:, j:] = (tgt[i:, j:] + m * arr[:dim - i, :dim - j]) % p
            acc = new
        H = sum(acc.values()) % p
        assert int(H.sum() % p) == pow(2, n, p)
        v = np.arange(dim)
        dot = lambda row, w: sum(int(a) * int(b) for a, b in zip(row, w)) % p
        residues.append((dot(H[k], np.maximum(v - k, 0)), int(H[:k, k:].sum() % p), dot(H[k], np.maximum(k - v, 0))))
    mod = 1
    res = [0, 0, 0]
    for p, r in zip(ps, residues):
        inv = pow(mod, -1, p)
        res = [a + mod * ((b - a) * inv % p) for a, b in zip(res, r)]
        mod *= p
    assert mod > n * 2**n
    return tuple(res)
