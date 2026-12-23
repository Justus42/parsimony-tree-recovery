"""The list of maps for which the bounds have to be reproduced."""
from model import JOIN, S3, T3, apply, block, join_block, matmul, multisets, op, triple, word

N0 = 5                 # smallest number of leaves of an arm with an exchange and two blocks


def exchanges():
    """(name, 5x5 matrix, leaves added): one exchange passed by the arm; its other arms are blocks of size 1, 2."""
    out = []
    for b in (1, 2):
        for c in (1, 2):
            out.append(('A%d%d' % (b, c), op(T3, S3, 0, (None, block(b), block(c))), b + c))
            out.append(('B%d%d' % (b, c), op(T3, S3, 1, (block(b), None, block(c))), b + c))
            out.append(('C%d%d' % (b, c), op(T3, S3, 2, (block(b), block(c), None)), b + c))
    for a in (1, 2):
        for b in (1, 2):
            for c in (1, 2):
                out.append(('N%d%d%d' % (a, b, c), op(JOIN, JOIN, 0, (None, triple(a, b, c))), a + b + c))
    return out


def gaps():
    """the gaps of at least two blocks that have to be checked (see BEWEIS.md, section 5)"""
    return multisets((1, 2, 3), 2) + multisets((1, 2), 3)


def steps():
    """maps ball -> ball: two or three more blocks, or an exchange followed by a gap"""
    out = [('gap%s' % (g,), word(g), sum(g)) for l in (2, 3) for g in multisets((1, 2), l)]
    for name, M, d in exchanges():
        for g in gaps():
            out.append((name + 'gap%s' % (g,), matmul(word(g), M), d + sum(g)))
    seen = set()           # several exchanges give the same matrix
    return [s for s in out if not (str(s[1]) in seen or seen.add(str(s[1])))]


def starts():
    """states after the first exchange and a gap: (name, state, leaves)"""
    out = []
    for a in (1, 2):
        for b in (1, 2):
            for c in (1, 2):
                for g in gaps():
                    out.append(('start%d%d%d%s' % (a, b, c, g), apply(word(g), triple(a, b, c)), a + b + c + sum(g)))
    return out
