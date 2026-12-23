"""Exact model: blocks, rooted pairs of trees and the linear maps that act on their states.

Polynomials in z are lists of integers (index = power of z).
Fitch messages are written 1, -1 (the two states) and 0 (both states, "*").

A *block* is a rooted subtree with d leaves that T and S share.  Its message is 1 (or -1) for X(d)
colourings and 0 for Y(d) colourings, weighted by z^(number of changes).

A *rooted pair* (T', S') on n leaves has the state (x, y, q, a, b), each a polynomial in z that
counts colourings with weight z^(changes on T'):
    x = #(T-message 1), y = #(T-message 0),
    q = #(1, -1), a = #(1, 0), b = #(0, 1)      (T-message, S-message).
For every rooted pair x = X(n), y = Y(n); a block has q = a = b = 0.
"""
import itertools


def add(p, q, c=1):
    r = [0] * max(len(p), len(q))
    for i, v in enumerate(p):
        r[i] += v
    for i, v in enumerate(q):
        r[i] += c * v
    while r and r[-1] == 0:
        r.pop()
    return r


def mul(p, q):
    if not p or not q:
        return []
    r = [0] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        if v:
            for j, w in enumerate(q):
                r[i + j] += v * w
    return r


_X = [[], [1], [1]]


def X(d):
    while len(_X) <= d:
        _X.append(add(_X[-1], [0] + [2 * c for c in _X[-2]]))
    return _X[d]


def Y(d):
    if d == 0:
        return [1]
    return [0] + [2 * c for c in X(d - 1)] if d > 1 else []


def merge(a, b):
    """Fitch step: message of the parent and number of changes (0 or 1)."""
    if a == 0:
        return b, 0
    if b == 0:
        return a, 0
    return (a, 0) if a == b else (0, 1)


def evaluate(tree, msg):
    """Message at the root and number of changes; the leaves of `tree` are indices into msg."""
    if isinstance(tree, int):
        return msg[tree], 0
    a, c = evaluate(tree[0], msg)
    b, d = evaluate(tree[1], msg)
    r, e = merge(a, b)
    return r, c + d + e


# number of colourings with (T-message, S-message) = (u, v) as a combination of x, y, q, a, b
CELL = {(1, 1): {0: 1, 2: -1, 3: -1}, (1, -1): {2: 1}, (1, 0): {3: 1}, (0, 1): {4: 1}, (0, 0): {1: 1, 4: -2}}
CELL.update({(-u, -v): f for (u, v), f in list(CELL.items())})


def rows_of(u, v):
    return [r for r, ok in ((0, u == 1), (1, u == 0), (2, (u, v) == (1, -1)),
                            (3, (u, v) == (1, 0)), (4, (u, v) == (0, 1))) if ok]


def zero():
    return [[[] for _ in range(5)] for _ in range(5)]


def op(treeT, treeS, slot, states):
    """5x5 matrix (entries: polynomials) of the map 'state of arm `slot`' -> 'state of the composed pair'.

    states[i] is the state of arm i for i != slot.
    """
    m = len(states)
    M = zero()
    for f in itertools.product((1, -1, 0), repeat=m):
        for g in itertools.product((1, -1, 0), repeat=m):
            (u, cost), (v, _) = evaluate(treeT, f), evaluate(treeS, g)
            rows = rows_of(u, v)
            if not rows:
                continue
            w = [0] * cost + [1]
            for i in range(m):
                if i != slot:
                    c = []
                    for k, cf in CELL[f[i], g[i]].items():
                        c = add(c, states[i][k], cf)
                    w = mul(w, c)
            if w:
                for k, cf in CELL[f[slot], g[slot]].items():
                    for r in rows:
                        M[r][k] = add(M[r][k], w, cf)
    return M


def matmul(P, Q):
    R = zero()
    for i in range(5):
        for j in range(5):
            for k in range(5):
                R[i][j] = add(R[i][j], mul(P[i][k], Q[k][j]))
    return R


def apply(P, v):
    r = [[] for _ in range(5)]
    for i in range(5):
        for k in range(5):
            r[i] = add(r[i], mul(P[i][k], v[k]))
    return r


def block(d):
    return [X(d), Y(d), [], [], []]


JOIN = (0, 1)
T3, S3 = ((0, 1), 2), ((0, 2), 1)      # the exchange ((A,B),C) -> ((A,C),B)


def join_block(d):
    return op(JOIN, JOIN, 0, (None, block(d)))


def triple(a, b, c):
    """State of the pair ((a,b),c), ((a,c),b) of three blocks."""
    return apply(op(T3, S3, 0, (None, block(b), block(c))), block(a))


def word(sizes):
    """Join blocks of the given sizes one after the other."""
    M = None
    for d in sizes:
        M = join_block(d) if M is None else matmul(join_block(d), M)
    return M


def multisets(sizes, length):
    return list(itertools.combinations_with_replacement(sizes, length))
