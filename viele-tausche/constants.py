"""Floating point search for the constants of the ball (not part of the proof).  Writes ergebnisse/constants.json."""
import json
import math
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

import certify as ce
from model import X, Y, add
from tasks import N0, starts, steps

STEPS = steps()


def job(a):
    i, t, hyps = a
    _, M, d = STEPS[i]
    row = [[t[1] * c for c in p] for p in M[ce.LETTER[t[0]]]]
    for extra in (1, 2, 3):
        c = ce.best_constant(row, d, hyps, t, N0, extra)
        if c == c:
            break
    return i, t[:4], c * ce.UNIT


def main(weights=(('Y', 1), ('Y', 2)), delta=3.):
    """smallest solution of C = max(start, all maps applied to C) + delta, iterated from below on the critical maps"""
    t0 = time.time()
    base = {(f, g, m, W): 0. for m, W in weights for f in 'qab' for g in (1, -1)}
    for _, v, n in starts():
        for (f, g, m, W) in base:
            s, b = ce.fcoef([g * c for c in v[ce.LETTER[f]]], W - n), ce.fcoef(ce.maj(m, n), W - n)
            r = max((x / y for x, y in zip(s, b) if y > 1e-9), default=0)
            base[f, g, m, W] = max(base[f, g, m, W], r * ce.UNIT)
    C = {k: c + delta for k, c in base.items()}
    act, final = {i for i, s in enumerate(STEPS) if s[0].startswith('gap')}, False
    with Pool() as pool:
        for it in range(200):
            hyps = [k + (c,) for k, c in C.items()]
            todo = range(len(STEPS)) if final else sorted(act)
            up, bad, who = dict(base), 0, {}
            for i, k, c in pool.imap_unordered(job, [(i, t, hyps) for i in todo for t in hyps], chunksize=4):
                bad += c != c
                if c > up[k]:
                    up[k], who[k] = c, i
            change = max(up[k] + delta - C[k] for k in C)
            if final or it % 5 == 0:
                print('%4.0fs' % (time.time() - t0), 'maps', len(todo), 'failed', bad, 'change %.2f' % change,
                      [round(c) for c in C.values()], flush=True)
            if final and change < 1:
                break
            if final:
                act |= {i for i in who.values()}
            C = {k: max(C[k], up[k] + delta) for k in C}
            final = change < .2
    C = {k: math.ceil(c) for k, c in C.items()}
    out = [list(k) + [c] for k, c in C.items()]
    print(out)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ergebnisse', 'constants.json'), 'w') as f:
        json.dump(out, f)


if __name__ == '__main__':
    main()
