"""Chains of exchanges as groups of unlimited size between large gaps (BEWEIS.md, section 6).  Exact, all sizes.

K is the ball of viele-tausche/BEWEIS.md.  A chain that begins behind another group and a large gap receives a state in
K/169 with at least five leaves, and the sum of its own contributions starts with 0.  Checked here:
  1. all conditions of prove_sum.py hold for such a beginning (F(D) is 0, the rest is a consequence of K/169);
  2. six common blocks lead from the bounds INNER into K.
The bounds themselves behind a gap: prove_ball.py.
"""
import sys
import time
from fractions import Fraction
from itertools import combinations_with_replacement
from multiprocessing import Pool

from bounds import INNER, K, K_SMALL
from functional import certify, laurent, pull
from model import join_block
from prove_sum import CONDITIONS


def begin(h):
    return certify((h[0], None, h[2]), [], K_SMALL, exts=(3, 6), n0=5)[0]


def into_K(V):
    return certify(V, [], INNER, exts=(3, 6))[0]


def main():
    t0 = time.time()
    block = {d: (str(d), [[laurent(p, -d) for p in row] for row in join_block(d)], d, None) for d in (1, 2, 3)}
    with Pool() as pool:
        a = pool.map(begin, CONDITIONS)
        print('conditions at the beginning of a chain behind a gap: %d of %d' % (sum(a), len(a)), [h[0] for h, x in zip(CONDITIONS, a) if not x][:5], flush=True)
        todo = []
        for k in K:
            for sizes in combinations_with_replacement((1, 2, 3), 6):
                V = k
                for d in sizes:
                    V = pull(V, block[d])
                todo.append(V)
        b = pool.map(into_K, todo)
        print('six blocks lead into K: %d of %d certificates' % (sum(b), len(b)), [V[0] for V, x in zip(todo, b) if not x][:5])
    c, blocks = Fraction(1), 6                              # K -> 9/25 K after 8 or 9 blocks: viele-tausche/prove_tree.py
    while c > Fraction(1, 169):
        c, blocks = c * Fraction(9, 25), blocks + 8
    print('from a chain into K/169: %d blocks (95 are assumed)' % blocks)
    good = all(a) and all(b) and blocks <= 95 and Fraction(1, 22) * Fraction(9, 25) ** 2 <= Fraction(1, 169)
    print('%.0f s' % (time.time() - t0), file=sys.stderr)
    print('ALL PROVED' if good else 'NOT PROVED')
    return good


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
