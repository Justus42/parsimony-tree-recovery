"""Searches the finite list of conditions used by prove_sum.py.  Not part of the proof.

Start with F(0), F(1), F(2) >= 0.  For every condition h and every letter l: is "h after l" a consequence of the
conditions found so far and of the bounds INNER?  If not, add it to the list, after an exchange with the disturbance
taken 5/4 times (this makes the list finite: with 5/4 = 1 it keeps growing).
usage: conditions.py SECONDS [PROCESSES]      writes ergebnisse/conditions.json
"""
import json
import os
import sys
import time
from multiprocessing import Pool

from bounds import INNER
from functional import F, HERE, INFLATION, LETTERS, STARTS, certify, holds_on_start, inflate, key, pull, trivial


def job(a):
    V, H = a
    near = sorted((h for h in H if h[1] <= V[1] + 2), key=lambda h: (h[1] > V[1], -h[1]))
    for hyps in [near[:30]] + [near[:140]] * (len(near) > 30):
        if certify(V, hyps, INNER, deltas=(1e-4, 1e-6), exts=(3,))[0]:
            return True
    return False


def main():
    t0, H, seen, pending, proved = time.time(), [], set(), [], 0

    def push(h):
        for l in LETTERS:
            V = pull(h, l)
            if not trivial(V) and key(V) not in seen:
                seen.add(key(V))
                pending.append(V)

    for f in F:
        push(f)
    with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else None) as pool:
        n = 8 * pool._processes
        while pending and time.time() - t0 < float(sys.argv[1]):
            pending.sort(key=lambda V: V[1])
            now, pending[:] = pending[:n], pending[n:]
            while now:
                members = {key(h) for h in H}
                now = [V for V in now if key(V) not in members]
                r = pool.map(job, [(V, H) for V in now], chunksize=1)
                proved += sum(r)
                now = [V for V, ok in zip(now, r) if not ok]
                if now:
                    V = now.pop(0)
                    W = inflate(V, INFLATION) if len(V[0].split()[0]) > 1 else V
                    if not all(holds_on_start(W, s) for s in STARTS):
                        W = V
                    H.append(W)
                    seen.add(key(W))
                    push(W)
            print('%.0f s: %d conditions, %d consequences, %d open' % (time.time() - t0, len(H), proved, len(pending)), flush=True)
    if pending:
        print('NOT CLOSED')
        return False
    with open(os.path.join(HERE, 'ergebnisse', 'conditions.json'), 'w') as f:
        json.dump([h[0] for h in H], f, indent=0)
    print('closed: %d conditions' % len(H))
    return True


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
