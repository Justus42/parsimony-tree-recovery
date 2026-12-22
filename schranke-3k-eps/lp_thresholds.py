"""How far do the old tools (schranke-5k: drift bounds, flow lemma, charges) reach?  Floating point, a hint only.

For fixed k: smallest n for which the linear program of ../schranke-5k/make_certificates.py finds a table for (U)
resp. (L), with the table sizes below.  (L) is
skipped for k > 20, its program gets large and (U) is the bottleneck.  Needs numpy and scipy.  Usage: python3 lp_thresholds.py [k ...]
"""
import os, sys
from multiprocessing import Pool
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'schranke-5k'))
import make_certificates as mc


def feasible(kind, k, n):
    mc.C = n - 5 * k
    for R, E in ([(min(k, 10), 8), (min(k, 18), 16)] if kind == 'U' else [(6, 0), (12, 0)]):
        if mc.build(kind, k, R, E, False)[0].solve() is not None: return True
    return False


def threshold(a):
    kind, k = a
    lo, hi = 3 * k + 2, 5 * k + 3
    while hi - lo > 1:
        m = (lo + hi) // 2
        if feasible(kind, k, m): hi = m
        else: lo = m
    return kind, k, hi


if __name__ == '__main__':
    ks = list(map(int, sys.argv[1:])) or [4, 5, 6, 8, 10, 15, 20, 30, 45, 60]
    jobs = [(q, k) for k in ks[::-1] for q in 'UL' if q == 'U' or k <= 20]
    with Pool() as p: res = {(a, k): n for a, k, n in p.imap_unordered(threshold, jobs)}
    for (a, k), n in sorted(res.items(), key=lambda q: (q[0][0] == 'L', q[0][1])):
        print('(%s) k=%d: n >= %d = 4k + %d' % (a, k, n, n - 4 * k))
