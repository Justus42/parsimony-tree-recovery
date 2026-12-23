"""The disturbance stays bounded without any distance between the exchanges (BEWEIS.md, section 4).  Exact, all sizes.

Claim: every state after the first exchange and any word of letters satisfies the bounds OUTER, MIDDLE and INNER.
Proof by looking back, one set after the other.  For a target h and a last letter l we need "known bounds => h after l",
known = the set before (proved already) and the set itself (induction on the length of the word).  If there is no
certificate, we ask for "known bounds => h after l' l" for every letter l' in front, and so on.  A word without
certificate is also checked on the states with which a history can begin:
  * the eight states after the first exchange (exact evaluation),
  * all states with at least five leaves in K/169, i.e. behind another group and a large gap (one certificate).
usage: prove_ball.py [1|2|3]     (one set only; all three are needed)
"""
import sys
import time
from multiprocessing import Pool

from bounds import INNER, K_SMALL, MIDDLE, OUTER
from functional import LETTERS, STARTS, certify, holds_on_start, pull

STAGES = [('OUTER', OUTER, OUTER), ('MIDDLE', MIDDLE, OUTER + MIDDLE), ('INNER', INNER, MIDDLE + INNER)]
known = []


def init(x):
    known[:] = x


def job(V):
    return certify(V, [], known, deltas=(1e-4, 1e-6), exts=(3,))[0]


def on_starts(V):
    return all(holds_on_start(V, s) for s in STARTS)


def behind_gap(V):
    return certify(V, [], K_SMALL, exts=(3, 6), n0=5)[0]


def stage(name, targets, hypotheses):
    t0 = time.time()
    with Pool(initializer=init, initargs=(hypotheses,)) as pool:
        a, b = pool.map(on_starts, targets), pool.map(behind_gap, targets)
        good = all(a) and all(b)
        print('%s: %d bounds; %d hold on the start states, %d in K/169' % (name, len(targets), sum(a), sum(b)), flush=True)
        todo = [pull(h, l) for h in targets for l in LETTERS]
        for depth in range(1, 13):
            r = pool.map(job, todo, chunksize=2)
            bad = [V for V, ok in zip(todo, r) if not ok]
            a, b = pool.map(on_starts, bad, chunksize=8), pool.map(behind_gap, bad, chunksize=4)
            print('  words of %d letter(s): %d certificates, %d words go on; of these %d hold on the start states, %d in K/169'
                  % (depth, len(todo) - len(bad), len(bad), sum(a), sum(b)), flush=True)
            print('  %.0f s' % (time.time() - t0), file=sys.stderr, flush=True)
            good &= all(a) and all(b)
            if not bad or len(bad) > 900:
                break
            todo = [pull(V, l) for V in bad for l in LETTERS]
        good &= not bad
    print('%s %s' % (name, 'PROVED' if good else 'NOT PROVED'), flush=True)
    return good


def main():
    print('%d letters, %d start states' % (len(LETTERS), len(STARTS)))
    which = [int(a) - 1 for a in sys.argv[1:]] or [0, 1, 2]
    return all([stage(*STAGES[i]) for i in which])


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
