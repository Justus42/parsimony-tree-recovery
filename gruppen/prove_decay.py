"""Theorem C, step 2: a disturbance behind a group decays with the number of common blocks (BEWEIS.md, section 4).

A box (W; cq, ca, cb) means |q| <= cq X_n, |a| <= ca X_n, |b| <= cb Y_n at weight W.  Certificates, for every word of
L blocks of sizes 1, 2, 3 (this is enough for all sizes, blocks of size >= 4 reduce to these):
    box (W; 1,1,1)    ->  box (W-1; SHAPE * r)                       first blocks after a group
    box (W; SHAPE)    ->  box (W-1; SHAPE * r)                       lower the weight
    box (3; SHAPE)    ->  BALL * r
A certificate for one weight W holds for all larger W too: multiply everything by powers of u.
Finally G(m) is computed: after a group with m arms and G(m) or more common blocks the state lies in BALL * TARGET.
"""
import math
import os
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

from group import HERE                                                                       # sets the path
from certify import LETTER, UNIT, certify, ladd, laurent
from model import X, Y, multisets, word
from nonneg import prove
from prove_groups import BALL, LAMBDA

MAJ = {'q': 'X', 'a': 'X', 'b': 'Y'}
SHAPE = {'q': 104, 'a': 1024, 'b': 564}                    # unit 1/1024
ONE = {'q': 1024, 'a': 1024, 'b': 1024}
FIRST = [(4, 5, Fraction(8, 5)), (8, 4, Fraction(5, 4))]          # (smallest W, blocks, r)
LOWER = [(4, 4, Fraction(21, 25)), (8, 3, Fraction(19, 20))]
LAST = (9, Fraction(3, 4))
RHO = Fraction(9, 25)                                      # BALL -> BALL * RHO after 8 or 9 blocks: prove_tree.py
TARGET = Fraction(1, 22)
G_TABLE = {3: 46, 4: 54, 5: 61, 6: 67, 7: 73, 8: 79}       # result, recomputed and compared in main()


def box(W, c, r=1):
    return [(s, g, MAJ[s], W, math.floor(c[s] * r)) for s in 'qab' for g in (1, -1)]


def job(a):
    w, t, hyps, n0 = a
    return certify(word(w)[LETTER[t[0]]], sum(w), hyps, t, n0)


def kappa(lam):
    """smallest kappa (unit 1/1024) such that for an arm in BALL * lam, at weight 2,
    |p| + |q| + |a| <= kappa X_n  and  2|b| + |o| <= kappa Y_n"""
    C = {s: max(h[4] for h in BALL if h[0] == s and h[2:4] == ('Y', 2)) for s in 'qab'}
    c = 2 * (C['q'] + C['a'])
    k = max(UNIT, math.floor(UNIT + 4 * lam * C['b']))
    den = lam.denominator
    while True:
        k += 1
        # (k - 1024) X - lam * c * Y >= 0 at weight 2
        if k >= UNIT + 4 * lam * C['b'] and all(prove(ladd(laurent([(k - UNIT) * den * x for x in X(n)], 2 - n), laurent(
                Y(n), 2 - n), -c * lam.numerator)[0]) is not None for n in (5, 6, 7)):
            return Fraction(k, UNIT)


def gap(m, kap):
    """number of common blocks after a group with m arms that leads into BALL * TARGET"""
    W, blocks, c = 2 * (m - 1), 0, kap ** (m - 1)
    rules = FIRST
    while W > 3:
        _, L, r = [x for x in rules if x[0] <= W][-1]
        W, blocks, c, rules = W - 1, blocks + L, c * r, LOWER
    blocks, c = blocks + LAST[0], c * LAST[1]
    while c > TARGET:
        blocks, c = blocks + 8, c * RHO
    return blocks


def main():
    t0, good = time.time(), True
    tasks = []
    for W, L, r in FIRST:
        tasks.append(('first %d blocks, weight W >= %d -> W-1, factor %s' % (L, W, r), L, box(W, ONE), box(W - 1, SHAPE, r), 3))
    for W, L, r in LOWER:
        tasks.append(('%d blocks, weight W >= %d -> W-1, factor %s' % (L, W, r), L, box(W, SHAPE), box(W - 1, SHAPE, r), 5))
    L, r = LAST
    tasks.append(('%d blocks, weight 3 -> BALL, factor %s' % (L, r), L, box(3, SHAPE),
                  [h[:4] + (math.floor(h[4] * r),) for h in BALL], 5))
    with Pool() as pool:
        for name, L, hyps, targets, n0 in tasks:
            jobs = [(w, t, hyps, n0) for w in multisets((1, 2, 3), L) for t in targets]
            r = pool.map(job, jobs, chunksize=2)
            bad = [j[:2] for j, x in zip(jobs, r) if not x[0]]
            good &= not bad
            print('%s: certificates %d, failed %d' % (name, len(r), len(bad)), bad[:3] if bad else '', flush=True)
            print('   %.0f s' % (time.time() - t0), file=sys.stderr)
    kap = kappa(TARGET)
    assert TARGET <= LAMBDA and TARGET <= Fraction(1, 5)       # steps 1 and prove_tree.py, part 4
    simple = 2                                                 # after a simple exchange two blocks lead into BALL
    c = Fraction(1)
    while c > TARGET:
        simple, c = simple + 8, c * RHO
    print('kappa = %s (about %.4f) for arms in BALL * %s' % (kap, kap, TARGET))
    G = {m: max(gap(m, kap), simple) for m in range(3, 9)}
    print('G(m):', G)
    good &= G == G_TABLE
    print('ALL PROVED' if good else 'NOT PROVED')
    return good


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
