"""P_k, c_(k-1), N_k for pairs of trees that share m subtrees (blocks), exact integers, large n.

The number of characters on a subtree with given message and cost depends on its size only, so trees on the
blocks and the block sizes suffice.  Illustration for BEWEIS.md, section 9.  Usage: python3 check_blocks_large.py
"""
import itertools, math
from collections import defaultdict
from fractions import Fraction as F

OPP = {'a': 'b', 'b': 'a', '*': None}
SHIFT = 1200                                          # polynomials in z packed into big integers


def join(p, q): return q if p == '*' else p if q == '*' or p == q else '*'
def cost(p, q): return int(OPP[p] == q)


def fitch(tree, r):
    if isinstance(tree, int): return r[tree], 0
    (m1, c1), (m2, c2) = (fitch(t, r) for t in tree)
    return join(m1, m2), c1 + c2 + cost(m1, m2)


def table(m):                                         # packed polynomials for messages coloured / '*'
    X, Y = 1, 0
    for _ in range(m - 1): X, Y = X + Y, (2 * X) << SHIFT
    return X, Y


def stats(T, S, sizes, k):
    w = [table(m) for m in sizes]; joint = defaultdict(int)
    for r in itertools.product('ab*', repeat=len(sizes)):
        p = 1
        for q, (X, Y) in zip(r, w): p *= Y if q == '*' else X
        if p: joint[fitch(T, r)[1], fitch(S, r)[1]] += p
    mask = (1 << SHIFT) - 1
    co = lambda p, i: (p >> (SHIFT * i)) & mask if i >= 0 else 0
    P = c = N = A = 0
    for (t, s), p in joint.items():
        x = co(p, k - t); A += x; d = s - t
        P += max(d, 0) * x; N += max(-d, 0) * x
        c += sum(co(p, j - t) for j in range(k - d, k))   # t-score j <= k-1 and s-score j+d >= k
    return P, c, N, A


PAIRS = {
    'neighbour (2,2,2,n-6)': (((0, 1), (2, 3)), ((0, 2), (1, 3)), lambda n: (2, 2, 2, n - 6)),
    'neighbour, equal sizes': (((0, 1), (2, 3)), ((0, 2), (1, 3)), lambda n: (n // 4, n // 4, n // 4, n - 3 * (n // 4))),
    '5 blocks (n/2,2,1,2,n/2)': ((((((0, 1), 2), 3), 4)), ((0, 3), (1, (4, 2))), lambda n: ((n - 5) // 2, 2, 1, 2, n - 5 - (n - 5) // 2)),
    '7 blocks, size 7 each + rest': (((((((0, 1), 2), 3), 4), 5), 6), (((((3, 6), 1), 5), (0, 4)), 2), lambda n: (7,) * 6 + (n - 42,)),
}
if __name__ == '__main__':
    for k in (30, 100, 300):
        for eps in (F(1, 10), F(1, 4)):
            n = math.ceil((3 + eps) * k)
            for name, (T, S, size) in PAIRS.items():
                P, c, N, A = stats(T, S, size(n), k)
                assert P > c >= N, (n, k, name)
                print('n=%d k=%d %-30s P/c=%.4f N/c=%.4f c/|A_k|=%.2e' % (n, k, name, F(P, c), F(N, c), F(c, A)))
