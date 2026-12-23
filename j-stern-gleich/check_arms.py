"""Second check, exact integers: does the arm formula describe real trees?
For random trees R (N = 2..8 leaves) and random places p, q1, q2: Delta(T,S) is counted by Fitch over all 2^n colourings and
compared, coefficient by coefficient, with 2(1-z)h, where h is the trilinear form of check_certificate.py at the arms read off R.
Also: F = h u^(6-N)/z has positive coefficients (orders 0..25) and the direct coefficient [z^k](1+2z)^a Delta equals 2[w^(k-1)] F u^(n+2a-3k-3)."""
import random, sys
from itertools import product
from math import comb
from check_certificate import tensor, five_ops, check_automaton, pushed, compose, value, block, series, pmul, padd, trim, lin, ONE, \
    QFORM, PFORM, SIXSTATE, q_step, p_step, clean

def insert(t, e, l, name):
    u, v = e
    t[u] = [name if x == v else x for x in t[u]]; t[v] = [name if x == u else x for x in t[v]]
    t[name] = [u, v, l]; t[l] = [name]

def fitch(t, v, p, x):
    if len(t[v]) == 1 and p is not None:
        return {x[v]}, 0
    ch = [fitch(t, w, v, x) for w in t[v] if w != p]
    s, c = ch[0]
    for s2, c2 in ch[1:]:
        c += c2
        if s & s2: s = s & s2
        else: s = s | s2; c += 1
    return s, c

def length(t, x, r=0):
    s, c = fitch(t, t[r][0], r, x)
    return c + (x[r] not in s)

def arms(R, places):
    """put three marks on the edges, find the vertex where their paths meet, list the hanging blocks of each path"""
    t = {v: list(a) for v, a in R.items()}
    seg = {}
    for i, (u, v) in enumerate(places):              # marks on one edge in the given order from u to v
        key = frozenset((u, v))
        a, b = seg.get(key, (u, v))
        m = ('m', i)
        t[a] = [m if x == b else x for x in t[a]]; t[b] = [m if x == a else x for x in t[b]]
        t[m] = [a, b]; seg[key] = (m, b)
    def path(a, b):
        st = [[a]]
        while st:
            P = st.pop()
            if P[-1] == b: return P
            st += [P + [y] for y in t[P[-1]] if y not in P]
    size = lambda v, p: 1 if len(t[v]) == 1 else sum(size(w, v) for w in t[v] if w != p)
    P = [[path(('m', i), ('m', j)) for j in range(3)] for i in range(3)]
    c = next(v for v in P[0][1] if v in P[0][2] and v in P[1][2])
    out = []
    for i in range(3):
        Q = path(('m', i), c)
        out.append(tuple(size(w, v) for r, v in enumerate(Q[:-1]) for w in t[v] if w not in (Q[r + 1], Q[r - 1] if r else None)))
    return out

def general_ops(dmax):
    ops6 = {}
    for d in range(1, dmax + 1):
        pq, pp = pushed(QFORM, q_step, d), pushed(PFORM, p_step, d)
        ops6[d] = {n: (pq if st[3] is QFORM else pp)[st[0]] for n, st in SIXSTATE.items()}
    out = {}
    for d, A in ops6.items():
        out[d] = {n: clean({('D' if k == 'o' else k): p for k, p in (lin((ONE, A['o']), (ONE, A['m'])) if n == 'D' else A[n]).items() if k != 'm'})
                  for n in 'Dgbdk'}
    return out

def main(seed=1, cases=150):
    rng = random.Random(seed)
    T, ops = tensor(), general_ops(8)
    same = 0; big = 0; empty = 0
    for _ in range(cases):
        N = rng.randint(2, 8); n = N + 2; i, j = N, N + 1
        R = {0: [1], 1: [0]}
        for l in range(2, N):
            u = rng.choice(list(R)); insert(R, (u, rng.choice(R[u])), l, ('v', l))
        R = {(('b', v) if isinstance(v, int) and v >= N else v): a for v, a in R.items()}
        E = [(u, v) for u in R for v in R[u] if str(u) < str(v)]
        p, q1, q2 = (rng.choice(E) for _ in range(3))
        tr = {v: list(a) for v, a in R.items()}; insert(tr, p, i, 'P'); insert(tr, (i, 'P'), j, 'P2')
        s = {v: list(a) for v, a in R.items()}; insert(s, q1, i, 'Q1'); insert(s, ('Q1', q1[1]) if q1 == q2 else q2, j, 'Q2')
        D = [0] * (n + 1)
        for x in product((0, 1), repeat=n):
            t_, s_ = length(tr, x), length(s, x); D[t_] += s_ - t_
        A = arms(R, (q1, q2, p))
        assert sum(map(sum, A)) == N and sum(not a for a in A) <= 1
        same += q1 == q2; big += max(max(a, default=0) for a in A) > 2; empty += any(not a for a in A)
        vec = []
        for a in A:
            v = {'D': ONE}
            for d in a: v = {m: value(f, v) for m, f in ops[d].items()}
            vec.append(v)
        h = [0]
        for (a, b, c), q in T.items():
            h = padd(h, pmul(pmul(q, vec[0].get(a, [0])), pmul(vec[1].get(b, [0]), vec[2].get(c, [0]))))
        assert trim(pmul([2, -2], h)) == trim(D), (A, h, D)
        assert h[0] == 0 and min(series(h[1:], 6 - N, 25)) > 0
        for k in range(1, 9):
            for a in range(max(0, -(-(3 * k + 3 - n) // 2)), 14):
                e = n + 2 * a - 3 * k - 3
                lhs = sum(comb(a, m) * 2 ** m * D[k - m] for m in range(min(a, k) + 1) if k - m <= n)
                assert e >= 0 and lhs == 2 * series(h[1:], 6 - N + e, k - 1)[k - 1] and lhs > 0
    print(f'{cases} random cases, n = 4..10: Delta = 2(1-z)h and the substitution hold exactly, all values positive '
          f'({same} with both leaves on one edge, {empty} with an empty arm, {big} with a block of size > 2)')

if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
