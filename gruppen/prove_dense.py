"""Exchanges along a path with only ONE common block between neighbours (BEWEIS.md, section 6).  Exact, all sizes.

BALL1 is a larger ball than BALL.  Letters: a block of size 1, 2, 3, or an exchange followed by such a block.
Claim: every state after the first exchange, a block and any word of letters lies in BALL1 and satisfies
P = X_n - (q + a) >= 0 at weight 2.  Proof by looking back: for a target h and a last letter M we need
"BALL1 => h after M".  If there is no certificate, we ask for "BALL1 => h after M M'" for every letter M' in front, and
so on.  A word w without certificate is also checked on the states with which a history can begin:
  * all states 'first exchange, one block' (exact evaluation),
  * all states in BALL * TARGET, i.e. behind a group and a large gap (one certificate).
"""
import math
import os
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

from group import HERE                                                                       # sets the path
from certify import LETTER, UNIT, certify
from model import add, apply, join_block, matmul, mul, triple
from prove_decay import G_TABLE, RHO, TARGET
from prove_groups import BALL
from prove_path import TARGET_P, P_holds, bound_holds
from tasks import exchanges

N0 = 4
BALL1 = [(s, g, 'Y', W, c) for (s, g, W), c in zip([(s, g, W) for W in (1, 2) for s in 'qab' for g in (1, -1)],
                                                  (135, 125, 830, 810, 730, 700, 100, 95, 650, 630, 580, 545))]
SMALL = [h[:4] + (math.ceil(h[4] * TARGET),) for h in BALL]
TARGETS = BALL1 + [TARGET_P]


def letters():
    out = [('%d' % g, join_block(g), g) for g in (1, 2, 3)]
    out += [('%s.%d' % (name, g), matmul(join_block(g), M), d + g) for name, M, d in exchanges() for g in (1, 2, 3)]
    seen = set()
    return [x for x in out if not (str(x[1]) in seen or seen.add(str(x[1])))]


LETTERS = letters()
STARTS = [(apply(join_block(g), triple(a, b, c)), a + b + c + g)
          for a in (1, 2) for b in (1, 2) for c in (1, 2) for g in (1, 2, 3)]


def row_of(h):
    row = [[] for _ in range(5)]
    for x in h[0].split('+'):
        row[LETTER[x]] = [1]
    return row


def before(row, M):
    """the functional `row` after the map M"""
    out = [[] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            out[j] = add(out[j], mul(row[i], M[i][j]))
    return out


def job(a):
    (_, row, d, t), hyps = a
    return certify(row, d, hyps, TARGETS[t], N0)[0]


def on_starts(a):
    """the target after the word, for every start state"""
    word, t = a
    for v, n in STARTS:
        for i in reversed(word):                    # word is stored with the last letter first
            v, n = apply(LETTERS[i][1], v), n + LETTERS[i][2]
        if not (P_holds(v, n) if TARGETS[t] == TARGET_P else bound_holds(v, n, TARGETS[t])):
            return False
    return True


def gap_before_group():
    """common blocks that lead from BALL1 into BALL * TARGET (steps of 8 blocks, BALL -> BALL * RHO)"""
    c = max(Fraction(h[4], g[4]) for h in BALL1 for g in BALL if g[:4] == h[:4])
    blocks = 0
    while c > TARGET:
        blocks, c = blocks + 8, c * RHO
    return blocks


def main():
    t0, good = time.time(), True
    print('BALL1:', ', '.join('%s%s@%d %d' % (h[0], '+-'[h[1] < 0], h[3], h[4]) for h in BALL1))
    print('%d letters, %d start states' % (len(LETTERS), len(STARTS)))
    # weights and majorants agree, so BALL * TARGET lies in BALL1 if the constants do
    assert sorted(h[:4] for h in BALL) == sorted(h[:4] for h in BALL1)
    good &= all(s[4] <= h[4] for s in SMALL for h in BALL1 if s[:4] == h[:4])
    with Pool() as pool:
        good &= all(pool.map(on_starts, [((), t) for t in range(len(TARGETS))]))
        print('start states: %s' % ('ok' if good else 'FAILED'), flush=True)
        todo = [((i,), before(row_of(h), M), d, t) for t, h in enumerate(TARGETS) for i, (_, M, d) in enumerate(LETTERS)]
        for depth in range(1, 9):
            r = pool.map(job, [(x, BALL1) for x in todo], chunksize=4)
            bad = [x for x, ok in zip(todo, r) if not ok]
            nP = sum(TARGETS[x[3]] == TARGET_P for x in bad)
            print('words of %d letter(s): %d certificates, %d words go on (%d of them for P)' % (
                depth, len(todo) - len(bad), len(bad), nP), flush=True)
            print('   %.0f s' % (time.time() - t0), file=sys.stderr, flush=True)
            if bad:
                a = pool.map(on_starts, [(x[0], x[3]) for x in bad])
                b = pool.map(job, [(x, SMALL) for x in bad], chunksize=2)
                print('   these words on the start states: %d ok, %d failed; on BALL * %s: %d ok, %d failed' % (
                    sum(a), len(a) - sum(a), TARGET, sum(b), len(b) - sum(b)), flush=True)
                good &= all(a) and all(b)
            if not bad or len(bad) > 700:
                good &= not bad
                break
            todo = [(x[0] + (i,), before(x[1], M), x[2] + d, x[3]) for x in bad for i, (_, M, d) in enumerate(LETTERS)]
        else:
            good = False
    g = gap_before_group()
    print('from BALL1 into BALL * %s: %d blocks' % (TARGET, g))
    good &= g <= min(G_TABLE.values())
    print('ALL PROVED' if good else 'NOT PROVED')
    return good


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
