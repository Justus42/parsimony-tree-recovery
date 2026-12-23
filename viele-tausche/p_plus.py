"""P+ for all pairs on m blocks: F = R u^(8-n) has only positive coefficients as a series in w (exact, all orders).

Block sizes 1 and 2 are enough for all sizes (BEWEIS.md, section 3).  The only exception is m = 4 with sizes (2,2,2,2),
where F = 1.   usage: python3 p_plus.py m [part parts]
"""
import itertools
import math
import os
import subprocess
import sys
from multiprocessing import Pool

import numpy as np

from model import evaluate
from nonneg import prove

HERE = os.path.dirname(os.path.abspath(__file__))


def one_pair(a):
    T, S, m = a
    # D[number of '*' pattern][power of z] = sum of s - t
    D = np.zeros((1 << m, 2 * m), dtype=np.int64)
    for f in itertools.product((1, -1, 0), repeat=m):
        t, s = evaluate(T, f)[1], evaluate(S, f)[1]
        if s != t:
            stars = sum(1 << i for i in range(m) if f[i] == 0)
            D[stars, t + bin(stars).count('1')] += (s - t) * 2 ** bin(stars).count('1')      # Y_2 = 2z, X_2 = 1
    for i in range(m):                                  # sum over all star patterns inside the set of 2-blocks
        for q in range(1 << m):
            if q >> i & 1:
                D[q] += D[q ^ 1 << i]
    bad = []
    for q in range(1 << m):                             # Y_1 = 0: blocks outside q never send '*'
        n = m + bin(q).count('1')
        H = [int(x) for x in np.cumsum(D[q])]
        assert H[-1] == 0 and H[0] == 0
        R = [x // 2 for x in H[1:]]
        while R[-1] == 0:
            R.pop()
        F = {}
        for j, c in enumerate(R):                       # z^j = (u^2-1)^j / 2^j
            for i in range(j + 1):
                e = 2 * i + 8 - n
                F[e] = F.get(e, 0) + c * math.comb(j, i) * (-1) ** (j - i) * 2 ** (len(R) - j)
        if prove(F, strict=True) is None:
            bad.append((T, S, [2 if q >> i & 1 else 1 for i in range(m)], R))
    return bad


def main():
    m = int(sys.argv[1])
    part, parts = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 2 else (0, 1)
    lines = subprocess.run([sys.executable, '-B', os.path.join(HERE, '..', 'sieben-bloecke', 'pairs.py'), str(m)],
                           capture_output=True, text=True, check=True).stdout.split('\n')
    pairs = [parse(x, m) for x in lines if x.strip()][part::parts]
    with Pool() as pool:
        bad = [b for r in pool.imap_unordered(one_pair, pairs, chunksize=4) for b in r]
    print('m = %d, part %d of %d: %d pairs, %d cases, not proved: %d' % (m, part, parts, len(pairs), len(pairs) << m, len(bad)))
    for b in bad[:5]:
        print('  ', b)


def parse(line, m):
    trees = []
    for part in line.split('|'):
        stack = []
        for x in map(int, part.split()):
            if x < 0:
                b, a = stack.pop(), stack.pop()
                stack.append((a, b))
            else:
                stack.append(x)
        trees.append(stack.pop())
    return trees[0], trees[1], m


if __name__ == '__main__':
    main()
