"""Independent check by brute force: all 2^n characters, Sankoff costs, exact power series in w (Fractions).  About 20 s."""
import itertools
import random
from fractions import Fraction
from math import factorial

ORDERS = 25
INF = 10 ** 6


def leaves(t):
    return [t] if not isinstance(t, tuple) else leaves(t[0]) + leaves(t[1])


def drop(t, out):
    if not isinstance(t, tuple):
        return None if t in out else t
    a, b = drop(t[0], out), drop(t[1], out)
    return b if a is None else a if b is None else (a, b)


def sankoff(t, x):
    if not isinstance(t, tuple):
        return (0, INF) if x[t] else (INF, 0)
    a, b = sankoff(t[0], x), sankoff(t[1], x)
    return tuple(min(a[c], a[1 - c] + 1) + min(b[c], b[1 - c] + 1) for c in (0, 1))


def length(t, x):
    return min(sankoff(t, x))


def quotient(T, S):
    """R with sum_x z^t (s - t) = 2 z (1 - z) R(z)."""
    lab = sorted(leaves(T))
    assert lab == sorted(leaves(S))
    D = [0] * (len(lab) + 1)
    for bits in itertools.product((0, 1), repeat=len(lab) - 1):
        x = dict(zip(lab, (1,) + bits))
        t = length(T, x)
        D[t] += 2 * (length(S, x) - t)
    R, h = [], 0
    for d in D[1:]:
        h += d
        assert h % 2 == 0
        R.append(h // 2)
    assert h == 0 and D[0] == 0
    return R, len(lab)


def lead(T, S, k):
    """D_k = sum of l(x,S) - k over the characters with l(x,T) = k."""
    lab, total = sorted(leaves(T)), 0
    for bits in itertools.product((0, 1), repeat=len(lab) - 1):
        x = dict(zip(lab, (1,) + bits))
        if length(T, x) == k:
            total += 2 * (length(S, x) - k)
    return total


def power(e, k):
    """[w^k] u^e"""
    v = Fraction(1) if k == 0 else Fraction(e, factorial(k))
    for i in range(1, k):
        v *= 3 * k + e - 2 * i
    return v


def series(T, S):
    """F = R u^(8-n), z = w u^3."""
    if len(leaves(T)) < 4:
        return [Fraction(0)] * ORDERS
    R, n = quotient(T, S)
    return [sum(R[j] * power(3 * j + 8 - n, k - j) for j in range(min(k + 1, len(R)))) for k in range(ORDERS)]


def without(T, S, out):
    return series(drop(T, out), drop(S, out))


def slack(T, S, i, j):
    return [a - b for a, b in zip(series(T, S), without(T, S, {i, j}))]


def rest(T, S, i, j, l):
    """F(T,S) - F(-ij) - 2w F(-ijl)"""
    c = without(T, S, {i, j, l})
    return [a - 2 * b for a, b in zip(slack(T, S, i, j), [0] + c)]


def random_tree(labels):
    pool = list(labels)
    while len(pool) > 1:
        a = pool.pop(random.randrange(len(pool)))
        b = pool.pop(random.randrange(len(pool)))
        pool.append((a, b))
    return pool[0]


def cherries(T, n):
    """Cherries of the unrooted tree."""
    out = set()

    def rec(t):
        q = frozenset(leaves(t))
        for p in (q, frozenset(range(n)) - q):
            if len(p) == 2:
                out.add(p)
        if isinstance(t, tuple):
            rec(t[0])
            rec(t[1])
    rec(T)
    return sorted(map(sorted, out))


def ends(T, n):
    """(i, j, l): {i,j} a cherry of T and l the next leaf, or a leaf of the next cherry."""
    sets = set()

    def rec(t):
        q = frozenset(leaves(t))
        sets.add(q)
        sets.add(frozenset(range(n)) - q)
        if isinstance(t, tuple):
            rec(t[0])
            rec(t[1])
    rec(T)
    out = set()
    for c in sets:
        if len(c) == 2:
            for l in set(range(n)) - c:
                near = [l] if c | {l} in sets else [d for d in sets if len(d) == 2 and l in d and not d & c and c | d in sets]
                if near:
                    out.add(tuple(sorted(c)) + (l,))
    return sorted(out)


def formula_rest(T, S, i, j, l):
    """The formula for Br: only messages of T'' = T - ijl and local differences of s occur.  T must contain ((i,j),l)."""
    out = {i, j, l}
    T2, S2 = drop(T, out), drop(S, out)
    n = len(leaves(T))
    others = sorted(leaves(T2))
    D = [0] * (n + 3)
    Tl = drop(T, {i, j})
    for bits in itertools.product((0, 1), repeat=len(others)):
        x = dict(zip(others, bits))
        t2, s2 = length(T2, x), length(S2, x)

        def s(**kw):
            y = dict(x)
            names = {'i': i, 'j': j, 'l': l}
            keep = {names[a]: v for a, v in kw.items()}
            y.update(keep)
            return length(drop(S, out - set(keep)), y) - s2
        for c in (0, 1):
            y = dict(x)
            y[l] = c
            e = t2 + length(Tl, y) - t2          # t'' + [r = -c]
            base = s(l=c)
            D[e] += s(i=c, j=c, l=c) - base
            D[e + 1] += s(i=c, j=1 - c, l=c) + s(i=1 - c, j=c, l=c) - 2 * base - 2
            D[t2 + 1] += s(i=c, j=c, l=1 - c) - 1
    R, h = [], 0
    for d in D[1:]:
        h += d
        R.append(Fraction(h, 2))
    assert h == 0 and D[0] == 0
    return [sum(R[a] * power(3 * a + 8 - n, k - a) for a in range(min(k + 1, len(R)))) for k in range(ORDERS)]


def show(v, m=4):
    return ', '.join(str(x) for x in v[:m]) + ', ...  negative at orders ' + str([k for k, x in enumerate(v) if x < 0][:6])


def main():
    random.seed(1)
    # 1. J on random pairs, not used by step.py
    count = 0
    for _ in range(12):
        n = random.choice((8, 9, 10))
        T, S = random_tree(range(n)), random_tree(range(n))
        for i, j in cherries(T, n):
            assert min(slack(T, S, i, j)) >= 0
            count += 1
    print('1. J at %d cherries of random pairs, 8 to 10 leaves: no negative coefficient up to order %d' % (count, ORDERS - 1))
    # 2. formula for the rest
    for _ in range(6):
        n = random.choice((7, 8, 9))
        T = random_tree(list(range(3, n)) + [((0, 1), 2)])
        S = random_tree(range(n))
        assert rest(T, S, 0, 1, 2) == formula_rest(T, S, 0, 1, 2)
    print('2. Formula for the rest Br: equal to F(T,S) - F(-ij) - 2wF(-ijl) in 6 random cases')
    # 7. the form without power series
    worst = None
    for _ in range(40):
        n, k = random.choice(((6, 1), (9, 2), (10, 2)))
        T = random_tree(range(n))
        S = random_tree(range(n))
        for i, j in cherries(T, n):
            q = {i, j}
            v = lead(T, S, k) - lead(drop(T, q), drop(S, q), k) - 2 * lead(drop(T, q), drop(S, q), k - 1)
            worst = v if worst is None else min(worst, v)
    assert worst >= 0
    print('7. D_k(T,S) - D_k(-ij) - 2 D_(k-1)(-ij) for random pairs with (n,k) = (6,1), (9,2), (10,2): smallest value', worst)
    # 3. no end with Br >= 0
    T = (0, (((1, (((5, (8, 10)), 6), 7)), 4), ((2, 9), 3)))
    S = (0, ((4, 1), (3, (2, (9, (10, (8, (5, (7, 6)))))))))
    print('3. T =', T, '\n   S =', S)
    for i, j, l in ends(T, 11):
        print('   end (%d,%d),%d: Br = %s' % (i, j, l, show(rest(T, S, i, j, l))))
    for i, j in cherries(T, 11):
        print('   cherry %d,%d: J = %s' % (i, j, show(slack(T, S, i, j))))
    # 4. two neighbouring variants of J that are false
    T, S = (0, ((6, 4), (((5, 3), 2), 1))), (0, ((((4, 6), 2), (5, 3)), 1))
    print('4. T =', T, 'S =', S, '\n   leaves 3,4 (no cherry of T): F(T,S) - F(-ij) = %s' % show(slack(T, S, 3, 4)))
    T, S = (0, (6, ((((2, 4), 3), (1, 5)), 7))), (0, (2, ((5, 4), ((3, 6), (7, 1)))))
    a, b = (0, 6), (1, 5)
    v = [x - y for x, y in zip(slack(T, S, *a), slack(drop(T, set(b)), drop(S, set(b)), *a))]
    print('   T =', T, 'S =', S, '\n   difference of J(0,6) with and without cherry 1,5: %s' % show(v))
    # 5. a strongly negative rest
    T, S = (0, (2, ((4, (((7, 1), 6), 3)), (5, 8)))), (0, (2, (4, (3, (((1, (8, 5)), 7), 6)))))
    F, r = series(T, S), rest(T, S, 0, 2, 5)
    print('5. T =', T, 'S =', S, '\n   end (0,2),5: Br/F at orders 0, 1, 2, 10, 24: %s' % [round(float(r[k] / F[k]), 3) for k in (0, 1, 2, 10, 24)])
    # 8. J fails for one cherry, n = 15
    T = (0, (3, ((5, 13), (((6, (9, (((((11, 10), 7), 12), 8), 4))), 1), (14, 2)))))
    S = (0, (3, (((2, 14), (12, (8, ((9, (6, 1)), 4)))), (7, ((11, 10), (5, 13))))))
    print('8. T =', T, 'S =', S)
    for i, j in cherries(T, 15):
        print('   cherry %d,%d: J = %s' % (i, j, show(slack(T, S, i, j))))
    # 6. every T with 9 or 10 leaves and every S != T: some cherry {i,j} of T has T - ij != S - ij
    for n in (8, 9, 10):
        shapes, bad, seen = set(), 0, 0
        for T in all_trees(n):
            k = shape(T, n)
            if k in shapes:
                continue
            shapes.add(k)
            c = cherries(T, n)
            i, j = c[0]
            T0 = drop(T, {i, j})
            for S1 in insert_unrooted(T0, i):
                for S in insert_unrooted(S1, j):
                    if splits(S, n) != splits(T, n):
                        seen += 1
                        bad += all(splits(drop(S, set(q)), n) == splits(drop(T, set(q)), n) for q in c)
        print('6. n = %d: %d shapes of T, %d trees S with S - ij = T - ij at the first cherry, of these equal at all cherries: %d' % (n, len(shapes), seen, bad))


def splits(t, n):
    full, out = frozenset(leaves(t)), set()

    def rec(t):
        q = frozenset(leaves(t))
        if 1 < len(q) < len(full) - 1:
            out.add(frozenset((q, full - q)))
        if isinstance(t, tuple):
            rec(t[0])
            rec(t[1])
    rec(t)
    return out


def insert(t, leaf):
    out = [(t, leaf)]
    if isinstance(t, tuple):
        out += [(a, t[1]) for a in insert(t[0], leaf)] + [(t[0], b) for b in insert(t[1], leaf)]
    return out


def insert_unrooted(t, leaf):
    """leaf at every edge; t is rooted on an edge, the two edges at the root are one."""
    return [(t, leaf)] + [(a, t[1]) for a in insert(t[0], leaf)[1:]] + [(t[0], b) for b in insert(t[1], leaf)[1:]]


def all_trees(n):
    """One tree per shape at least: grow representatives of the shapes leaf by leaf."""
    reps = [((0, 1), 2)]
    for m in range(4, n + 1):
        seen, new = set(), []
        for t in reps:
            for s in insert_unrooted(t, m - 1):
                k = shape(s, m)
                if k not in seen:
                    seen.add(k)
                    new.append(s)
        reps = new
    return reps


def shape(t, n):
    adj, new = {}, [n]

    def link(a, b):
        adj.setdefault(a, []).append(b)
        adj.setdefault(b, []).append(a)

    def rec(t):
        if not isinstance(t, tuple):
            return t
        a, b = rec(t[0]), rec(t[1])
        new[0] += 1
        link(new[0], a)
        link(new[0], b)
        return new[0]
    link(rec(t[0]), rec(t[1]))

    def name(v, p):
        return '(' + ''.join(sorted(name(x, v) for x in adj[v] if x != p)) + ')'
    return min(name(adj[i][0], i) for i in range(n))


if __name__ == '__main__':
    main()
