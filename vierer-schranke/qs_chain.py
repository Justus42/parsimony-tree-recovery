from qs_doubled import *


def st(sz):  # block state (single message) of clade size m: {u:P}
    return {1: Pp(sz), -1: Pp(sz), 0: 2 * z * Pp(sz - 1) if sz > 1 else Z0}


class L2:  # labelled blocks
    pass


def cl_tree(sz):  # caterpillar clade labels
    t = B.ctr
    B.ctr += 1
    for _ in range(sz - 1):
        t = (t, B.ctr)
        B.ctr += 1
    return t


def moved(mv, left, chain, right):
    """T: left end = (left, mv), chain blocks, right end ; S: mv sits at right end instead. sizes"""
    B.ctr = 0
    m = cl_tree(mv)
    l = cl_tree(left)
    ch = [cl_tree(c) for c in chain]
    r = cl_tree(right)
    t = (l, m)
    s = l
    for c in ch:
        t = (t, c)
        s = (s, c)
    T = (t, r)
    S = (s, (r, m))
    n = B.ctr
    D = Z0
    sm = st(mv)
    sl = st(left)
    sr = st(right)
    for um, pm in sm.items():
        if pm == 0:
            continue
        cur = {}
        for ul, pl in sl.items():
            if pl == 0:
                continue
            a, e = mg(ul, um)
            o = cur.get((a, ul), (Z0, Z0))
            P = pm * pl
            Q = (-e) * P
            if e:
                P *= z
                Q *= z
            cur[(a, ul)] = (o[0] + P, o[1] + Q)
        for c in chain:
            nx = {}
            for (a, b), (P, Q) in cur.items():
                for u, p in st(c).items():
                    if p == 0:
                        continue
                    a2, e = mg(a, u)
                    b2, f = mg(b, u)
                    P2 = P * p
                    Q2 = Q * p + (f - e) * P2
                    if e:
                        P2 *= z
                        Q2 *= z
                    o = nx.get((a2, b2), (Z0, Z0))
                    nx[(a2, b2)] = (o[0] + P2, o[1] + Q2)
            cur = nx
        for (a, b), (P, Q) in cur.items():
            for u, p in sr.items():
                if p == 0:
                    continue
                _, e = mg(a, u)
                w, f = mg(u, um)
                _, f2 = mg(b, w)
                P2 = P * p
                Q2 = Q * p + (f + f2 - e) * P2
                if e:
                    Q2 *= z
                D += Q2
    b = B(n, {(0, 0): (Z0, D)}, T, S)
    return b


def run(name, b, extra=()):
    n = b.n
    K = (n - 3) // 3
    r, s = beta(b, sorted({K, K - 1, K // 2, K + 1} - {0} | set(extra)))
    print(name, "n", n, [(k, a, None if x is None else float(x)) for k, a, x in r], "sumP %.3f" % s, flush=True)


if __name__ == "__main__":
    import random

    # control: brute force compare D
    b = moved(2, 2, [1, 1, 1], 2)
    t = tree = None
    from lp_base import tree_len
    import numpy as np

    x = tree_len(b.t, b.n)
    y = tree_len(b.u, b.n)
    print([int(((y - x) * (x == k)).sum()) for k in range(5)], b.st[(0, 0)][1].coeffs())
    for mv in (1, 2, 3):
        for e in (1, 2, 3):
            for cb in (1, 2, 3):
                for m in (3, 10, 30, 60):
                    if m * cb <= 62:
                        run(("mv", mv, "ends", e, "chain", cb, "x", m), moved(mv, e, [cb] * m, e))
