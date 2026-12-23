"""F(e) >= 0 for exchanges along a path without any distance (BEWEIS.md, section 5).  Exact, all sizes.

ergebnisse/conditions.json is a finite list of conditions h >= 0, h a functional of the extended state.  Checked here:
  1. every condition, and F(0), F(1), F(2) >= 0, holds on the eight states with which a history begins;
  2. for every condition h, and h = F(0), F(1), F(2), and every letter l: "h after l" is a condition of the list, or a
     non-negative combination of F(0), F(1), F(2), or a consequence of the conditions and the bounds INNER;
  3. for e = 1, 2 and every exchange l even  F(e) - 2^-10 X_n u^(2-n) >= 0 after l.  X_n u^(2-n) has only positive
     coefficients for n >= 3, so F(e) has only positive coefficients.
By induction on the length of the word all conditions hold after every word.  The list itself needs no proof.
usage: prove_sum.py [part parts]      (part = 0 .. parts-1; default: everything)
"""
import json
import os
import sys
import time
from multiprocessing import Pool

from bounds import INNER
from functional import F, HERE, INFLATION, LETTERS, STARTS, ZERO, certify, holds_on_start, inflate, key, pull, trivial

BY_NAME = {l[0]: l for l in LETTERS}


def parse(name):
    """'[A22 1 [N222 F0]]' -> functional; brackets = disturbance taken INFLATION/64 times"""
    todo = name.replace('[', '[ ').replace(']', ' ]').split()

    def read(i):
        if todo[i] == '[':
            V, i = read(i + 1)
            assert todo[i] == ']'
            return inflate(V, INFLATION), i + 1
        if todo[i][0] == 'F':
            return F[int(todo[i][1:])], i + 1
        V, j = read(i + 1)
        return pull(V, BY_NAME[todo[i]]), j

    V, i = read(0)
    assert i == len(todo) and V[0] == name
    return V


with open(os.path.join(HERE, 'ergebnisse', 'conditions.json')) as _f:
    CONDITIONS = [parse(name) for name in json.load(_f)]
MEMBERS = {key(h) for h in CONDITIONS}


def strict(e):
    """F(e) - 2^-10 X_n u^(2-n)"""
    return ('F%d-' % e, e, [({2: -1}, 10)] + [ZERO] * 4)


def job(V):
    """how 'V >= 0' follows"""
    if trivial(V):
        return 'trivial'
    if key(V) in MEMBERS:
        return 'member'
    near = sorted((h for h in CONDITIONS if h[1] <= V[1] + 2), key=lambda h: (h[1] > V[1], -h[1]))
    for hyps in (near[:30], near, near[:15], near[:50]):
        if certify(V, hyps, INNER, deltas=(1e-4, 1e-6), exts=(3, 5))[0]:
            return 'certificate'
    for hyps in (near[:30], near, near[:15], near[:50]):                 # rarely needed
        if certify(V, hyps, INNER, deltas=(1e-3, 1e-5, 1e-7), exts=(2, 3, 4))[0]:
            return 'certificate'
    return 'OPEN ' + V[0]


def main():
    t0 = time.time()
    part, parts = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (0, 1)
    good = all(holds_on_start(h, s) for h in F + CONDITIONS for s in STARTS)
    print('%d conditions, %d letters; on the start states: %s' % (len(CONDITIONS), len(LETTERS), 'ok' if good else 'FAILED'))
    tasks = [pull(h, l) for h in F + CONDITIONS for l in LETTERS]
    extra = [pull(strict(e), l) for e in (1, 2) for l in LETTERS if l[3]]
    with Pool() as pool:
        for text, todo in (('conditions after one letter', tasks[part::parts]), ('strict form', extra[part::parts])):
            r = pool.map(job, todo, chunksize=2)
            bad = [x for x in r if x[:4] == 'OPEN']
            print('%s: %d cases, %d trivial, %d members, %d certificates, %d open' % (
                text, len(r), r.count('trivial'), r.count('member'), r.count('certificate'), len(bad)), bad[:5], flush=True)
            good &= not bad
    print('%.0f s' % (time.time() - t0), file=sys.stderr)
    print(('ALL PROVED' if parts == 1 else 'PART %d OF %d PROVED' % (part, parts)) if good else 'NOT PROVED')
    return good


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
