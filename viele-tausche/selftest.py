"""Independent checks of the formulas in BEWEIS.md by counting all 2^n colourings (n <= 13), plus tests of nonneg.py."""
import itertools
import math
import random
from fractions import Fraction

from model import JOIN, S3, T3, X, Y, add, apply, block, join_block, mul, op, triple
from nonneg import U, prove

random.seed(7)


def series(F, K, scale=1):
    """[w^k] for k < K of the Laurent polynomial F = {exponent: coefficient}"""
    return [sum(Fraction(c) * U(e, k) for e, c in F.items()) / math.factorial(k) / scale for k in range(K)]


def rooted(tree, x):
    """Fitch by sets on nested tuples; leaves are integers.  Returns (set as bit mask, changes)."""
    if isinstance(tree, int):
        return 1 << x[tree], 0
    a, c = rooted(tree[0], x)
    b, d = rooted(tree[1], x)
    return (a & b, c + d) if a & b else (a | b, c + d + 1)


def delta(T, S, n):
    """Delta(z) = sum over all 2^n colourings of z^t (s - t)"""
    r = [0] * (n + 1)
    for x in itertools.product((0, 1), repeat=n):
        t, s = rooted(T, x)[1], rooted(S, x)[1]
        r[t] += s - t
    return r


def R_of(D):
    """Delta = 2 z (1 - z) R"""
    h, acc = [], 0
    for c in D:
        acc += c
        h.append(acc)
    assert h[-1] == 0 and h[0] == 0 and all(c % 2 == 0 for c in h)
    r = [c // 2 for c in h[1:]]
    while r and r[-1] == 0:
        r.pop()
    return r


def state(T, S, n):
    r = [[0] * (n + 1) for _ in range(5)]
    for x in itertools.product((0, 1), repeat=n):
        (u, t), (v, _) = rooted(T, x), rooted(S, x)
        for i, ok in enumerate((u == 1, u == 3, (u, v) == (1, 2), (u, v) == (1, 3), (u, v) == (3, 1))):
            r[i][t] += ok
    return [add(p, []) for p in r]


class Labels:
    def __init__(self):
        self.n = 0

    def tree(self, d):
        """random rooted tree with d new leaves"""
        if d == 1:
            self.n += 1
            return self.n - 1
        i = random.randint(1, d - 1)
        return (self.tree(i), self.tree(d - i))


def path_pair(events, sizes):
    """Builds (T, S) along a path.  events: 'g' = common subtree, 'A','B','C' = exchange on the path (three ways to
    enter it), 'N' = exchange hanging from the path.  `terms` collects what the sum formula needs."""
    L = Labels()
    d = sizes()
    T = S = L.tree(d)
    v, terms = block(d), []
    for ev in events:
        if ev == 'g':
            d = sizes()
            t = L.tree(d)
            T, S, v = (T, t), (S, t), apply(join_block(d), v)
        elif ev == 'N':
            a, b, c = sizes(), sizes(), sizes()
            ta, tb, tc = L.tree(a), L.tree(b), L.tree(c)
            terms.append(('N', v, (a, b, c), L.n))
            T, S = (T, ((ta, tb), tc)), (S, ((ta, tc), tb))
            v = apply(op(JOIN, JOIN, 0, (None, triple(a, b, c))), v)
        else:
            b, c = sizes(), sizes()
            tb, tc = L.tree(b), L.tree(c)
            terms.append(('path', v, (b, c), L.n))
            if ev == 'A':
                T, S = ((T, tb), tc), ((S, tc), tb)
                v = apply(op(T3, S3, 0, (None, block(b), block(c))), v)
            elif ev == 'B':
                T, S = ((tb, T), tc), ((tb, tc), S)
                v = apply(op(T3, S3, 1, (block(b), None, block(c))), v)
            else:
                T, S = ((tb, tc), T), ((tb, S), tc)
                v = apply(op(T3, S3, 2, (block(b), block(c), None)), v)
    return T, S, L.n, v, terms


def sum_formula(terms, n):
    """R = sum over the exchanges of X_a X_b X_c P(U), U = side of the path that is already exchanged; everything
    beyond the exchange (n - so_far leaves) is still common."""
    R = []
    for kind, v, sizes, so_far in terms:
        rest = n - so_far
        if kind == 'N':
            v = apply(join_block(rest), v)
        P = add(add(v[0], v[2], -1), v[3], -1)
        w = P if kind == 'N' else mul(P, X(rest))
        for d in sizes:
            w = mul(w, X(d))
        R = add(R, w)
    return R


def sizes_small():
    return random.choice((1, 1, 1, 2, 2, 3))


def test_model():
    for d in range(1, 9):
        t = Labels().tree(d)
        assert state(t, t, d) == [add(X(d), []), add(Y(d), []), [], [], []]
    for _ in range(25):
        a, b, c = (random.choice((1, 2, 3)) for _ in range(3))
        L = Labels()
        ta, tb, tc = L.tree(a), L.tree(b), L.tree(c)
        assert state(((ta, tb), tc), ((ta, tc), tb), L.n) == triple(a, b, c)
    for d in range(4, 30):     # recursion that reduces block sizes
        for f in (X, Y):
            assert f(d) == add(mul([1, 2], f(d - 2)), mul([0, 2], f(d - 3)))
    assert X(3) == add(mul([1, 2], X(1)), mul([0, 2], X(0))) and Y(3) == add(mul([1, 2], Y(1)), mul([0, 2], Y(0)))
    print('model: ok')


def test_nonneg():
    for e in range(-12, 13):                 # u^e * u^2 = u^e + 2 w u^(e+3)
        a, b, c = series({e: 1}, 30), series({e + 2: 1}, 30), series({e + 3: 1}, 30)
        assert all(b[k] == a[k] + (2 * c[k - 1] if k else 0) for k in range(30))
    for s in [Fraction(i, 7) for i in range(3, 90)]:     # bounds for Gamma(s+1/2)^2/Gamma(s)^2
        h2 = math.exp(2 * (math.lgamma(s + Fraction(1, 2)) - math.lgamma(s)))
        assert s - Fraction(1, 4) < h2 < s * s / (s + Fraction(1, 4))
    yes = no = undecided = 0
    for _ in range(3000):
        F = {e: random.randint(-9, 12) for e in random.sample(range(-9, 8), random.randint(1, 5))}
        k0 = prove(F)
        truth = all(sum(c * U(e, k) for e, c in F.items()) >= 0 for k in range(250))
        assert not (k0 is not None and not truth), F
        yes, no, undecided = yes + (k0 is not None), no + (not truth), undecided + (k0 is None and truth)
    print('nonneg: ok (%d proved, %d have a negative coefficient, %d undecided)' % (yes, no, undecided))


def check_pair(T, S, n):
    D = delta(T, S, n)
    R = R_of(D)
    F = {}
    for j, c in enumerate(R):                # R u^(8-n) as Laurent polynomial, times 2^len(R)
        for i in range(j + 1):
            e = 2 * i + 8 - n
            F[e] = F.get(e, 0) + c * math.comb(j, i) * (-1) ** (j - i) * 2 ** (len(R) - j)
    for k in range(1, n):                    # [z^k] Delta = 2 [w^(k-1)] R u^(5-3k)
        G = {e + n - 3 * k - 3: c for e, c in F.items()}
        assert 2 * series(G, k, 2 ** len(R))[k - 1] == (D[k] if k < len(D) else 0)
    return D, R


def test_sum_formula(rounds=60):
    outside = 0
    kinds = ['gAg', 'gBgg', 'gCgN', 'Agg', 'Ngg', 'gNgN', 'AggC', 'CggB', 'BggN', 'NggA', 'AB', 'NN', 'gAC', 'NgAg',
             'AggAg', 'CgC', 'AAA', 'NNN']
    for r in range(rounds):
        while True:
            T, S, n, v, terms = path_pair(kinds[r % len(kinds)], sizes_small if r % 2 else lambda: random.choice((1, 1, 1, 2)))
            if n <= 12:
                break
        if r % 6 == 0 and n <= 9:
            assert state(T, S, n) == v
        rest = random.choice((1, 2)) if n < 12 else 1
        L = Labels()
        L.n = n
        t = L.tree(rest)
        T, S, n = (T, t), (S, t), n + rest
        D, R = check_pair(T, S, n)
        assert R == sum_formula(terms, n), (kinds[r % len(kinds)], R, sum_formula(terms, n))
        for k in range(1, n):
            if n >= 3 * k + 3:
                assert D[k] > 0
            outside += D[k] < 0
    print('sum formula and [z^k] Delta = 2 [w^(k-1)] R u^(5-3k): ok for %d pairs; coefficients < 0 (all outside '
          'n >= 3k+3): %d' % (rounds, outside))


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def outside(t, sub, outer=None):
    """the rest of the tree, rooted where `sub` was attached"""
    if t == sub:
        return outer
    inner, other = t if leaves(sub)[0] in leaves(t[0]) else (t[1], t[0])
    return outside(inner, sub, other if outer is None else (other, outer))


def replace(t, sub, new):
    if t == sub:
        return new
    if isinstance(t, int):
        return t
    return (replace(t[0], sub, new), replace(t[1], sub, new))


def pick(t, free=True, prob=.75):
    """random set of disjoint inner edges below the root of t, ancestors first: list of (subtree, a, b, c)"""
    if isinstance(t, int):
        return []
    out = []
    kids = [k for k in (0, 1) if not isinstance(t[k], int)]
    used = None
    if free and kids and random.random() < prob:
        used = random.choice(kids)
        (a, b), c = t[used], t[1 - used]
        out.append((t, a, b, c))
    for k in (0, 1):
        out += pick(t[k], k != used, prob)
    return out


def test_general_trees(rounds=40):
    """sum formula for disjoint exchanges at arbitrary places of an arbitrary tree"""
    many = 0
    for _ in range(rounds):
        n = random.randint(7, 11)
        L = Labels()
        T = (L.tree(1), L.tree(n - 1))
        edges = pick(T[1])
        S, R = T, []
        for t, a, b, c in edges:
            P = state(outside(T, t), outside(S, t), n)          # leaves of t only contribute a factor 2 each
            m = 2 ** len(leaves(t))
            p = [x // m for x in add(add(P[0], P[2], -1), P[3], -1)]
            R = add(R, mul(mul(X(len(leaves(a))), X(len(leaves(b)))), mul(X(len(leaves(c))), p)))
            S = replace(S, t, ((a, c), b))
        assert R_of(delta(T, S, n)) == R
        many += len(edges) >= 3
    print('sum formula for exchanges at arbitrary places: ok for %d pairs, %d of them with 3 or more exchanges' % (rounds, many))


def test_long_paths(rounds=300):
    """Theorem A in numbers for longer paths (states instead of colourings), including n = 3k+3"""
    for _ in range(rounds):
        v, n, terms = block(1), 1, []
        for _ in range(random.randint(2, 7)):
            ev = random.choice('ABCN')
            s = [sizes_small() for _ in range(3)]
            terms.append(('N' if ev == 'N' else 'path', v, tuple(s if ev == 'N' else s[:2]), n + sum(s if ev == 'N' else s[:2])))
            if ev == 'N':
                v = apply(op(JOIN, JOIN, 0, (None, triple(*s))), v)
            else:
                i = 'ABC'.index(ev)
                arms = [block(s[0]), block(s[1])]
                arms.insert(i, None)
                v = apply(op(T3, S3, i, arms), v)
            n = terms[-1][3]
            for _ in range(random.randint(2, 3)):
                d = sizes_small()
                v, n = apply(join_block(d), v), n + d
        R = sum_formula(terms, n + 1)
        n += 1
        D = mul([0, 2, -2], R)
        for k in range(1, (n - 3) // 3 + 1):
            assert D[k] > 0
    print('long paths: [z^k] Delta > 0 for all k with n >= 3k+3 in %d random cases' % rounds)


def test_controls():
    """the exact checker must reject wrong claims"""
    from certify import LETTER, UNIT, _round, verify
    from prove_path import BALL, P_holds, bound_holds
    from tasks import N0, starts, steps
    st = starts()
    small = [h[:4] + (h[4] // 2,) for h in BALL]
    assert not all(bound_holds(v, n, h) for _, v, n in st for h in small)
    name, M, d = next(s for s in steps() if s[0] == 'gap(2, 2)')
    t = BALL[2]
    zero = [({}, 0)] * len(BALL)
    assert not verify(M[LETTER[t[0]]], d, BALL, t[:4] + (t[4] // 4,), N0, zero)[0]
    assert not P_holds([[], [], X(6), X(6), []], 6)
    print('controls: wrong claims are rejected')


if __name__ == '__main__':
    test_model()
    test_nonneg()
    test_sum_formula()
    test_general_trees()
    test_long_paths()
    test_controls()
