"""Theorem B: exact proof for exchanges at arbitrary places of a tree with large gaps at the branchings
(BEWEIS.md, section 6).  Uses the ball of Theorem A; run prove_path.py first.

BALL * s is the ball with all constants multiplied by s.  Maps that only add common blocks are homogeneous, so a
certificate "BALL -> BALL * r" also gives "BALL * s -> BALL * s r" for every s > 0.
"""
import itertools
import math
import sys
import time
from fractions import Fraction
from multiprocessing import Pool

from certify import LETTER, UNIT, certify, fcoef, ladd, laurent, scale
from model import JOIN, S3, T3, X, Y, add, evaluate, mul, multisets, word
from nonneg import prove
from prove_path import BALL, N0, P_job, STEPS, TARGET_P, summary
import prove_path

LAMBDA = Fraction(1, 5)       # after a large gap the state lies in BALL * LAMBDA
MU = Fraction(11, 20)         # crude box -> BALL * MU after 9 blocks
RHO7 = Fraction(11, 20)       # BALL -> BALL * RHO7 after 7 blocks
RHO = Fraction(9, 25)         # BALL -> BALL * RHO after 8 or 9 blocks
GAP = 17                      # number of blocks next to a branching
# after a branching or a big exchange: 17 = 9+8, 18 = 9+9, g >= 19: 9+8+(g-17);
# after a simple exchange: 2 blocks lead into BALL, then 15 = 8+7, 16 = 8+8, r >= 17: 8+7+(r-15)
assert max(MU, RHO, RHO7) * RHO <= LAMBDA
C = {h[:4]: h[4] for h in BALL}


def scaled(s):
    """target constants, rounded down"""
    return [h[:4] + (math.floor(h[4] * s),) for h in BALL]


def table(T, S, m):
    """for each output letter: {(cells of the arms, cost): multiplicity}; cells p=(1,1) q=(1,-1) a=(1,0) b=(0,1) o=(0,0)"""
    name = {(1, 1): 'p', (-1, -1): 'p', (1, -1): 'q', (-1, 1): 'q', (1, 0): 'a', (-1, 0): 'a', (0, 1): 'b',
            (0, -1): 'b', (0, 0): 'o'}
    out = {x: {} for x in 'qab'}
    for f in itertools.product((1, -1, 0), repeat=m):
        for g in itertools.product((1, -1, 0), repeat=m):
            (u, c), (v, _) = evaluate(T, f), evaluate(S, g)
            x = {(1, -1): 'q', (1, 0): 'a', (0, 1): 'b'}.get((u, v))
            if x:
                k = (''.join(name[t] for t in zip(f, g)), c)
                out[x][k] = out[x].get(k, 0) + 1
    return out


WEIGHT = {'p': 2, 'q': 1, 'a': 1, 'b': 1, 'o': 1}
DEN = 5 * UNIT


def majorant(cell, n, ball):
    """DEN * M with (M - cell) u^(weight-n) >= 0 and (M + cell) u^(weight-n) >= 0; arm in BALL/5 or a block"""
    if cell == 'p':       # p = x - q - a
        return add([DEN * c for c in X(n)], Y(n), (C['q', -1, 'Y', 2] + C['a', -1, 'Y', 2]) if ball else 0)
    if cell == 'o':       # o = y - 2b
        return [(DEN + (2 * C['b', -1, 'Y', 1] if ball else 0)) * c for c in Y(n)]
    return [max(C[cell, 1, 'Y', 1], C[cell, -1, 'Y', 1]) * c for c in Y(n)] if ball else []


def crude(tab, arms, W):
    """DEN^m * upper bounds for |q|, |a|, |b| of the composed pair"""
    out = []
    for x in 'qab':
        t = []
        for (cells, cost), mult in tab[x].items():
            assert sum(WEIGHT[c] for c in cells) - 3 * cost <= W
            p = [0] * cost + [mult]
            for cell, (n, ball) in zip(cells, arms):
                p = mul(p, majorant(cell, n, ball))
            t = add(t, p)
        out.append(t)
    return out


def box(tab, configs, W):
    """constants c with |q|,|a|,|b| <= c/UNIT * X_n at weight W for all configurations; found in floats, proved exactly"""
    m = len(configs[0])
    vals = [(sum(n for n, _ in arms), crude(tab, arms, W)) for arms in configs]
    best = [0., 0., 0.]
    for n, t in vals:
        big = fcoef(X(n), W - n)
        for i in range(3):
            small = fcoef([c / DEN ** m for c in t[i]], W - n)
            best[i] = max(best[i], max(s / b for s, b in zip(small, big) if b > 1e-9))
    const = [math.ceil(b * UNIT * 1.01) + 1 for b in best]
    ok = all(prove(ladd(scale(laurent(X(n), W - n), const[i] * DEN ** m), laurent(t[i], W - n), -UNIT)[0]) is not None
             for n, t in vals for i in range(3))
    return const, ok


def job(a):
    w, t, hyps, n0 = a
    return (w, t[:4]), certify(word(w)[LETTER[t[0]]], sum(w), hyps, t, n0)


def small_P(w):
    M, d = STEPS[w][1:]
    small = [h[:4] + (math.ceil(h[4] * LAMBDA),) for h in BALL]
    return (w,), certify([add(M[2][j], M[3][j]) for j in range(5)], d, small, TARGET_P, N0)


def main():
    t0, good = time.time(), True

    def report(name, ok):
        nonlocal good
        good &= ok
        print(name, 'ok' if ok else 'FAILED', flush=True)
        print('   %.0f s' % (time.time() - t0), file=sys.stderr, flush=True)

    ns = (N0, N0 + 1, N0 + 2)
    # |p| <= majorant and |o| <= majorant also from below; X_n - (q+a) >= 0 in BALL * LAMBDA
    low_p = C['q', 1, 'Y', 2] + C['a', 1, 'Y', 2] - C['q', -1, 'Y', 2] - C['a', -1, 'Y', 2]
    report('1. cells p and o from below:', 2 * C['b', 1, 'Y', 1] <= DEN and all(prove(
        ladd(laurent([2 * DEN * c for c in X(n)], 2 - n), laurent(Y(n), 2 - n), -low_p)[0]) is not None for n in ns))
    report('   P in BALL/5:', all(prove(ladd(laurent([DEN * c for c in X(n)], 2 - n), laurent(Y(n), 2 - n),
                                             -C['q', 1, 'Y', 2] - C['a', 1, 'Y', 2])[0]) is not None for n in ns))
    arm = [(n, True) for n in ns]
    blocks = [(d, False) for d in (1, 2, 3)]
    cj, ok = box(table(JOIN, JOIN, 2), list(itertools.product(arm, repeat=2)), 3)
    report('2. branching: |q|,|a|,|b| <= %s/%d X at weight 3:' % (cj, UNIT), ok)
    cn, ok = box(table(T3, S3, 3), [c for c in itertools.product(arm + blocks, repeat=3) if sum(b for _, b in c) >= 2], 5)
    report('   exchange with 2 or 3 changed arms: <= %s/%d X at weight 5:' % (cn, UNIT), ok)

    def words(lengths):
        return [w for l in lengths for w in multisets((1, 2, 3), l)]
    with Pool() as pool:
        def run(name, lengths, hyps, targets, n0):
            r = pool.map(job, [(w, t, hyps, n0) for w in words(lengths) for t in targets], chunksize=2)
            report('3. %s: %s:' % (name, summary(r)), all(x[0] for _, x in r))
        run('2 or 3 blocks, BALL -> BALL', (2, 3), BALL, BALL, N0)
        run('7 blocks, BALL -> BALL * %s' % RHO7, (7,), BALL, scaled(RHO7), N0)
        run('8 or 9 blocks, BALL -> BALL * %s' % RHO, (8, 9), BALL, scaled(RHO), N0)
        for name, c, W in (('branching', cj, 3), ('big exchange', cn, 5)):
            hyps = [(x, g, 'X', W, k) for x, k in zip('qab', c) for g in (1, -1)]
            run('9 blocks after a %s -> BALL * %s' % (name, MU), (9,), hyps, scaled(MU), 2 * N0)
        r = pool.map(small_P, range(len(STEPS)))
        report('4. P after a map from tasks.steps() applied to BALL/5: %s:' % summary(r), all(x[0] for _, x in r))
    print('ALL PROVED' if good else 'NOT PROVED')
    return good


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
