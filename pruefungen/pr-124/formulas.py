"""Reviewer's brute-force check of the formulas in gemeinsame-kirsche/BERICHT.md (all 2^n characters, trees really pruned).
 A  Satz 2, with Br summed from its definition;  B  Br = 0 for a common block ((i,j),l)
 C  D_k identity behind "Ohne Potenzreihen", with series in w;  D  L is equivalent to J for a common cherry
 E  F(d) - F(d-2) = 2w F(d-3) for a cherry inside a common block with d >= 3 leaves, block of any shape
 F  the pair with n = 15"""
import itertools
import random
from fractions import Fraction as Q


def leaves(t):
    return [t] if not isinstance(t, tuple) else leaves(t[0]) + leaves(t[1])


def prune(t, out):
    if not isinstance(t, tuple):
        return None if t in out else t
    a, b = prune(t[0], out), prune(t[1], out)
    return b if a is None else a if b is None else (a, b)


def cost(t, x):
    """(cheapest with root 1, with root -1), Sankoff"""
    if not isinstance(t, tuple):
        return (0, 99) if x[t] == 1 else (99, 0)
    a, b = cost(t[0], x), cost(t[1], x)
    return (min(a[0], a[1] + 1) + min(b[0], b[1] + 1), min(a[1], a[0] + 1) + min(b[1], b[0] + 1))


def l(t, x):
    return min(cost(t, x))


def add(p, q, c=1, shift=0):
    p += [0] * (len(q) + shift - len(p))
    for i, v in enumerate(q):
        p[i + shift] += c * v
    return p


def trim(p):
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def delta(T, S):
    L, D = leaves(T), [0] * 20
    for v in itertools.product((1, -1), repeat=len(L)):
        x = dict(zip(L, v))
        t = l(T, x)
        D[t] += l(S, x) - t
    return trim(D)


def quot(D):                      # D / (2z(1-z))
    H, s = [], 0
    for v in D:
        s += v
        H.append(s)
    assert s == 0 and (not H or H[0] == 0) and all(v % 2 == 0 for v in H)
    return trim([v // 2 for v in H[1:]])


N = 14


def mul(a, b):
    r = [Q(0)] * N
    for i, v in enumerate(a):
        if v:
            for j in range(N - i):
                r[i + j] += v * b[j]
    return r


u = [Q(1)] + [Q(0)] * (N - 1)     # u^2 = 1 + 2 w u^3 by iteration, coefficient by coefficient
for k in range(1, N):
    c = mul(u, mul(u, u))[k - 1] * 2
    u[k] = (c - sum(u[i] * u[k - i] for i in range(1, k))) / 2
inv = [Q(1)] + [Q(0)] * (N - 1)
for k in range(1, N):
    inv[k] = -sum(u[i] * inv[k - i] for i in range(1, k + 1))


def power(e):
    r = [Q(1)] + [Q(0)] * (N - 1)
    for _ in range(abs(e)):
        r = mul(r, u if e > 0 else inv)
    return r


def series(R, e):                 # R(z) u^e with z = w u^3
    r = [Q(0)] * N
    for j, c in enumerate(R):
        r = [a + c * b for a, b in zip(r, [Q(0)] * j + power(e + 3 * j)[:N - j])]
    return r


def F(T, S):
    return series(quot(delta(T, S)), 8 - len(leaves(T)))


def rnd(L):
    L = list(L)
    random.shuffle(L)
    while len(L) > 1:
        a = L.pop(random.randrange(len(L)))
        b = L.pop(random.randrange(len(L)))
        L.append((a, b))
    return L[0]


def rest(T, S, i, j, k):
    """sum in Satz 2 (without the factor u^(8-n)/(2z(1-z))), T = (T'', ((i,j),k)) rooted at the end"""
    T2, S2, B = prune(T, {i, j, k}), prune(S, {i, j, k}), [0] * 20
    S1 = prune(S, {i, j})
    L = leaves(T2)
    for v in itertools.product((1, -1), repeat=len(L)):
        x = dict(zip(L, v))
        a, b = cost(T2, x)
        t, r = min(a, b), 0 if a == b else 1 if a < b else -1
        s2 = l(S2, x)
        for c in (1, -1):
            s = lambda p, q, m: l(S, {**x, i: p, j: q, k: m})
            s1 = l(S1, {**x, k: c})
            e = t + (r == -c)
            B[e] += s(c, c, c) - s1
            B[e + 1] += s(c, -c, c) + s(-c, c, c) - 2 * s1 - 2
            B[t + 1] += s(c, c, -c) - s2 - 1
    return B


def main():
    random.seed(5)
    n_a = zero = 0
    for n in (5, 6, 7, 8, 9):
        for _ in range(40):
            T, S = (rnd(range(3, n)), ((0, 1), 2)), rnd(range(n))
            D = add([0] * 20, delta(prune(T, {0, 1}), prune(S, {0, 1})))
            D = add(D, D[:19], 2, 1)
            D = add(D, delta(prune(T, {0, 1, 2}), prune(S, {0, 1, 2})), 2, 1)
            D = add(D, rest(T, S, 0, 1, 2))
            assert trim(D) == delta(T, S)
            n_a += 1
            S = rnd(list(range(3, n)) + [((0, 1), 2)])
            assert not any(rest(T, S, 0, 1, 2))
            zero += 1
    print('A Satz 2: %d random pairs, n = 5..9, equal   B common end: %d, Br = 0' % (n_a, zero))
    c = d = 0
    for n in (6, 7, 8, 9, 10):
        for _ in range(8):
            T, S = (rnd(range(2, n)), (0, 1)), rnd(range(n))
            D, D1 = delta(T, S) + [0] * 20, delta(prune(T, {0, 1}), prune(S, {0, 1})) + [0] * 20
            J = [a - b for a, b in zip(F(T, S), F(prune(T, {0, 1}), prune(S, {0, 1})))]
            for k in range(1, 6):
                assert D[k] - D1[k] - 2 * D1[k - 1] == 2 * mul(J, power(n - 3 * k - 3))[k - 1]
                c += 1
            S = rnd(list(range(2, n)) + [(0, 1)])
            J = [a - b for a, b in zip(F(T, S), F(prune(T, {0, 1}), prune(S, {0, 1})))]
            R1, R0 = quot(delta(prune(T, {0}), prune(S, {0}))), quot(delta(prune(T, {0, 1}), prune(S, {0, 1})))
            assert J == series(trim(add(add([0] * 20, R1), R0, -1)), 7 - (n - 1))
            d += 1
    print('C D_k identity: %d cases (n, k)   D rule for a common cherry: %d pairs' % (c, d))
    e = 0
    for size in (3, 4, 5, 6):
        for _ in range(10):
            m = random.choice((3, 4, 5))
            o, b = list(range(10, 10 + m)), list(range(2, size))
            B = rnd(b + [(0, 1)])
            T, S = rnd(o + [B]), rnd(o + [B])
            f = F(T, S)
            f2 = F(prune(T, {0, 1}), prune(S, {0, 1}))
            f3 = F(prune(T, {0, 1, 2}), prune(S, {0, 1, 2}))
            assert [a - v for a, v in zip(f, f2)] == [Q(0)] + [2 * v for v in f3[:N - 1]]
            e += 1
    print('E cherry inside a common block of 3..6 leaves: %d pairs' % e)
    T = (0, (3, ((5, 13), (((6, (9, (((((11, 10), 7), 12), 8), 4))), 1), (14, 2)))))
    S = (0, (3, (((2, 14), (12, (8, ((9, (6, 1)), 4)))), (7, ((11, 10), (5, 13))))))
    f = F(T, S)
    for q in ({0, 3}, {2, 14}, {5, 13}, {10, 11}):
        print('F n = 15, cherry %s: %s' % (sorted(q), ', '.join(str(a - b) for a, b in list(zip(f, F(prune(T, q), prune(S, q))))[:5])))


main()
