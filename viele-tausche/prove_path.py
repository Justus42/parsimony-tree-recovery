"""Theorem A: exact proof for exchanges along a path with gaps of at least two blocks (BEWEIS.md, sections 4 and 5).

All statements are proved with integers:
  1. every state after the first exchange and a gap lies in the ball and satisfies P: X_n - (q + a) >= 0 at weight 2;
  2. every map in tasks.steps() sends the ball into itself (one certificate per map and per bound);
  3. every state reached satisfies P.  For most maps M, "ball => P after M" has a certificate.  For the others we ask
     for "ball => P after M' and then M" with every map M' in front, and check M applied to every start state.
"""
import json
import os
import sys
import time
from multiprocessing import Pool

from certify import LETTER, UNIT, certify, ladd, laurent, maj, scale
from model import X, add, apply, matmul
from nonneg import prove
from tasks import N0, starts, steps

HERE = os.path.dirname(os.path.abspath(__file__))
STEPS = steps()
with open(os.path.join(HERE, 'ergebnisse', 'constants.json')) as f:
    BALL = [tuple(h) for h in json.load(f)]
TARGET_P = ('q+a', 1, 'X', 2, UNIT)


def bound_holds(state, n, h):
    f, g, m, W, C = h
    F = ladd(scale(laurent(maj(m, n), W - n), C), laurent(state[LETTER[f]], W - n), -g * UNIT)
    return prove(F[0]) is not None


def P_holds(state, n):
    F = ladd(laurent(X(n), 2 - n), laurent(add(state[2], state[3]), 2 - n), -1)
    return prove(F[0]) is not None


def ball_job(a):
    i, t = a
    name, M, d = STEPS[i]
    return (name, t[:4]), certify(M[LETTER[t[0]]], d, BALL, t, N0)


def P_job(w):
    """w = indices of maps, applied from left to right"""
    M, d = STEPS[w[0]][1:]
    for i in w[1:]:
        M, d = matmul(STEPS[i][1], M), d + STEPS[i][2]
    return w, certify([add(M[2][j], M[3][j]) for j in range(5)], d, BALL, TARGET_P, N0)


def summary(results):
    good = [r for _, r in results if r[0]] or [(0, 0, 0)]
    return 'certificates %d, failed %d, largest k0 %d, smallest margin %.0e' % (
        len(results), sum(not r[0] for _, r in results), max(r[1] for r in good), min(r[2] for r in good))


def main():
    t0 = time.time()
    clock = lambda: print('   %.0f s' % (time.time() - t0), file=sys.stderr, flush=True)
    print('constants, unit 1/%d: %s' % (UNIT, ', '.join('%s%s %s@%d %d' % (f, '+-'[g < 0], m, W, C) for f, g, m, W, C in BALL)))
    st = starts()
    assert min(n for _, _, n in st) == N0
    ok1 = all(bound_holds(v, n, h) for _, v, n in st for h in BALL) and all(P_holds(v, n) for _, v, n in st)
    print('1. %d start states: %s' % (len(st), 'ok' if ok1 else 'FAILED'), flush=True)
    clock()
    with Pool() as pool:
        r = pool.map(ball_job, [(i, t) for i in range(len(STEPS)) for t in BALL], chunksize=4)
        ok2 = all(x[0] for _, x in r)
        print('2. ball into itself: %d maps, %s' % (len(STEPS), summary(r)), flush=True)
        for k, x in r:
            if not x[0]:
                print('   FAILED', k, x[1])
        clock()
        todo, ok3 = [(i,) for i in range(len(STEPS))], True
        for depth in range(1, 4):
            r = pool.map(P_job, todo, chunksize=2)
            bad = [w for w, x in r if not x[0]]
            print('3. P after the last %d map(s): %s' % (depth, summary(r)), flush=True)
            clock()
            if not bad:
                break
            print('   refined:', ', '.join(' then '.join(STEPS[i][0] for i in w) for w in bad[:12]))
            for w in bad:
                for _, v, n in st:
                    for i in w:
                        v, n = apply(STEPS[i][1], v), n + STEPS[i][2]
                    ok3 &= P_holds(v, n)
            todo = [(i,) + w for w in bad for i in range(len(STEPS))]
        else:
            ok3 = False
        print('   refined maps applied to the start states: %s' % ('ok' if ok3 else 'FAILED'))
    good = ok1 and ok2 and ok3
    print('ALL PROVED' if good else 'NOT PROVED')
    return good


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
