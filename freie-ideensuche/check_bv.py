"""Tests of the binomial comparison (BV) from BERICHT.md, section 3:

    (j+1) h_{j+1} >= (n-5-2j) h_j     for T != S and 3j <= n-6        (BV)
    the same also for 3j = n-5, except four common cherries, n = 8     (BV+)

h_j = sum over colourings with l(x,T) <= j of l(x,S) - l(x,T). Exact integer arithmetic.
Run: python3 check_bv.py [--n10]     (about 2 minutes, with --n10 about 8 more)"""
import random
import sys
import time
from fractions import Fraction

import numpy as np

from ptools import (P, all_trees, bv_quotients, lead, nni_neighbours, polymul, profile, rand_tree, score, splits,
                    spr_random)


def unrooted_shape(tree, n):
    adj, cnt = {}, [n]

    def build(t):
        if isinstance(t, int):
            return t
        me = cnt[0]
        cnt[0] += 1
        adj[me] = []
        for c in t:
            ch = build(c)
            adj[me].append(ch)
            adj.setdefault(ch, []).append(me)
        return me

    r = build(tree[0])
    adj.setdefault(n - 1, []).append(r)
    adj[r].append(n - 1)

    def sh(v, p):
        ch = [w for w in adj[v] if w != p]
        return "." if not ch else "(" + "".join(sorted(sh(w, v) for w in ch)) + ")"

    return min("".join(sorted([sh(v, w), sh(w, v)])) for v in adj for w in adj[v] if v < w)


class Stats:
    def __init__(self):
        self.pairs = 0
        self.viol = []
        self.worst = {}

    def add(self, h, n, where):
        self.pairs += 1
        for j, q in bv_quotients(h, n):
            kind = "range" if 3 * j <= n - 6 else "extended"
            if q < 1 and not (n == 8 and h[:3] == [0, 2, 0]):
                self.viol.append((n, j, kind, h, where))
            key = (n, j, kind)
            if key not in self.worst or q < self.worst[key][0]:
                self.worst[key] = (q, h)

    def report(self, title, show=True):
        print(title, "| profiles:", self.pairs, "| violations:", len(self.viol))
        for v in self.viol[:5]:
            print("   VIOLATION", v)
        if show:
            for key in sorted(self.worst):
                q, h = self.worst[key]
                print("   n=%d j=%d %-8s min quotient %.4f  h=%s" % (key + (float(q), h[:key[0] // 2])))


def positive_control():
    T = (((0, 1), (2, 3)), ((4, 5), (6, 7)))
    S = (((0, 1), (4, 5)), ((2, 3), (6, 7)))
    assert lead(T, S, 8) == [0, 2, -2, 0, 0] and profile(T, S, 8)[:3] == [0, 2, 0]
    # the range-free version must fail: neighbour with blocks (2,2,2,6), n = 12, j = 3
    h = [0] + [2 * x for x in P(6)] + [0, 0]
    assert 4 * h[4] < (12 - 5 - 6) * h[3]
    print("positive control passed: (8,2) negative, range-free version fails at (2,2,2,6)")


def exhaustive(n):
    trees = all_trees(n)
    reps = {}
    for T in trees:
        if len(reps) == {8: 4, 9: 6, 10: 11}[n]:
            break
        reps.setdefault(unrooted_shape(T, n), T)
    top = (n - 5) // 3 + 1
    mats = []
    for T in reps.values():
        t = score(T, n)
        L = np.stack([(t <= j) for j in range(top + 1)]).astype(np.float32)
        base = np.array([float((t * (t <= j)).sum()) for j in range(top + 1)])
        mats.append((L, base))
    st, t0 = Stats(), time.time()
    for a in range(0, len(trees), 40000):
        blk = np.stack([score(S, n) for S in trees[a:a + 40000]]).astype(np.float32)
        for L, base in mats:
            H = np.rint(blk @ L.T - base[None, :]).astype(np.int64)
            for row in np.unique(H, axis=0):
                h = [int(v) for v in row]
                if any(h):
                    st.add(h + [0], n, "exhaustive")
    st.report("all pairs, n = %d (%d shapes of T, %d trees S, %.0f s)" % (n, len(reps), len(trees), time.time() - t0))
    return st


def neighbours_by_formula(nmax=60):
    st = Stats()
    for n in range(8, nmax + 1):
        for a in range(1, n // 4 + 1):
            for b in range(a, (n - a) // 3 + 1):
                for c in range(b, (n - a - b) // 2 + 1):
                    R = polymul(polymul(P(a), P(b)), polymul(P(c), P(n - a - b - c)))
                    st.add([0] + [2 * x for x in R] + [0, 0], n, (a, b, c, n - a - b - c))
    st.report("all neighbour size patterns, n = 8..%d (formula)" % nmax, show=False)
    for n in (11, 14, 17, 20, 29, 44, 59):
        key = (n, (n - 5) // 3, "extended")
        print("   n=%d extended index: min quotient %.4f" % (n, float(st.worst[key][0])))
    for n in (12, 21, 30, 60):
        key = (n, (n - 6) // 3, "range")
        print("   n=%d top index in range (the conjecture itself): min quotient %.4f" % (n, float(st.worst[key][0])))


def hard_pairs():
    st = Stats()
    L = []
    # pairs at which other auxiliary statements of this repository fell (see the reports named in BERICHT.md)
    L.append(("three-leaf step, n=15", (0, ((3, (((7, (10, (((6, (13, ((12, (9, 14)), 11))), 8), 1))), 2), 5)), 4)),
              (0, (4, ((3, (8, (((1, (7, ((12, (13, 11)), (9, 14)))), 10), 6))), (2, 5))))))
    L.append(("D1, n=11", (0, (7, ((8, 4), (((10, (2, ((3, 6), 9))), 1), 5)))),
              (0, (6, (3, (7, (9, (2, (10, (1, (4, (8, 5))))))))))))
    L.append(("regraft step, n=13", (0, (((((1, ((3, 8), 12)), 2), 7), 5), (4, (((6, 9), 11), 10)))),
              (0, (((((1, ((3, (8, (6, 9))), 12)), 2), 7), 5), (4, (11, 10))))))
    for n in (14, 17, 20):      # V family: end cherry of a caterpillar moves to the other end
        T = ((0, 1), 4)
        for i in range(5, n):
            T = (T, i)
        T = (T, (2, 3))
        S = ((0, (2, 3)), 1)
        for i in range(4, n):
            S = (S, i)
        L.append(("V family, n=%d" % n, T, S))

    def site(o, swap):
        K = [(o + 2 * i, o + 2 * i + 1) for i in range(4)]
        return (((K[0], K[2]), K[1]), K[3]) if swap else (((K[0], K[1]), K[2]), K[3])

    L.append(("two dense sites, n=18", ((site(0, 0), (8, 9)), site(10, 0)), ((site(0, 1), (8, 9)), site(10, 1))))
    L.append(("two dense sites, n=17", ((site(0, 0), 8), site(9, 0)), ((site(0, 1), 8), site(9, 1))))
    for name, T, S in L:
        n = len(T) and max(max(_flat(T)), max(_flat(S))) + 1
        h = profile(T, S, n)
        st.add(h, n, name)
        print("   %-24s quotients:" % name, [(j, round(float(q), 3)) for j, q in bv_quotients(h, n)])
    st.report("hard pairs from earlier counter-searches", show=False)


def _flat(t):
    return [t] if isinstance(t, int) else [x for c in t for x in _flat(c)]


def random_pairs():
    rng, st = random.Random(7), Stats()
    for n, N in ((11, 1500), (12, 1500), (13, 1000), (14, 700), (15, 400), (17, 60)):
        for it in range(N):
            T = rand_tree(n, rng)
            mode = it % 5
            if mode == 0:
                S = rand_tree(n, rng)
            elif mode == 1:
                S = rng.choice(nni_neighbours(T))
            else:
                S = T
                for _ in range(mode - 1 if mode < 4 else rng.randint(3, 7)):
                    S = spr_random(S, rng)
            if splits(T, n) != splits(S, n):
                st.add(profile(T, S, n), n, (T, S))
    st.report("random pairs, neighbours and trees after 1 to 7 regrafts, n = 11..17")


if __name__ == "__main__":
    positive_control()
    exhaustive(8)
    exhaustive(9)
    if "--n10" in sys.argv:
        exhaustive(10)
    neighbours_by_formula()
    hard_pairs()
    random_pairs()
