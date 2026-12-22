"""Finite tables behind the flip lemma (Umfaerbungslemma) in BEWEIS.md, section 3.

Messages: 'a', 'b' (forced colour) or '*' (both colours optimal).
Usage: python3 check_flip_lemma.py
"""
ROOT = 'ab*'
OPP = {'a': 'b', 'b': 'a', '*': None}


def join(p, q):
    if p == '*': return q
    if q == '*' or p == q: return p
    return '*'


def cost(p, q): return int(OPP[p] == q)


# K[m, m2][r]: bound for #(leaves not receiving their own colour, outside message m)
#            + #(leaves receiving the opposite colour, outside message m2)  -  4 * inner cost
K = {('a', 'b'): (1, 2, 0), ('a', '*'): (0, 2, 0), ('*', 'b'): (2, 1, 0),
     ('a', 'a'): (0, 2, -1), ('b', 'b'): (2, 0, -1), ('*', '*'): (1, 1, 0)}
# M[m][r]: bound for #(leaves receiving the opposite colour)  -  2 * inner cost
M = {'a': (0, 1, -1), 'b': (1, 0, -1), '*': (0, 0, 0)}

k = lambda m, m2, r: K[m, m2][ROOT.index(r)]
d = lambda m, r: M[m][ROOT.index(r)]

cases = 0
for m, m2 in K:
    for r in 'ab':                                 # a single leaf of colour r
        assert (m != r) + (m2 == OPP[r]) <= k(m, m2, r)
    for r1 in ROOT:
        for r2 in ROOT:                            # two subtrees joined at a node
            left = k(join(m, r2), join(m2, r2), r1) + k(join(m, r1), join(m2, r1), r2)
            assert left <= 4 * cost(r1, r2) + k(m, m2, join(r1, r2)); cases += 1
for m in M:
    for r in 'ab': assert (m == OPP[r]) <= d(m, r)
    for r1 in ROOT:
        for r2 in ROOT:
            assert d(join(m, r2), r1) + d(join(m, r1), r2) <= 2 * cost(r1, r2) + d(m, join(r1, r2)); cases += 1

# closing at the root leaf i of colour a; r is the message that i receives, v = inner cost + (r == b)
assert k('a', 'b', 'a') + 1 <= 2                   # flip lemma:   (n - u(x)) + d(y) <= 4v + 2
for r in ROOT:
    e = int(r == 'b')
    assert k('a', 'a', r) + (r != 'a') + e <= 4 * e    # drift:    (n - u) + d <= 4v
    assert d('a', r) + e <= 2 * e                      # d <= 2v
print('all', cases, 'join cases and the root cases hold')
