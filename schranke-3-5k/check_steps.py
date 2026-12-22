"""Plausibility tests of every step of BEWEIS.md on real trees, by brute force (standard library only). Evidence, not proof.

Trees are nested pairs of leaf numbers; the unrooted tree is the nested pair with leaf 0 attached at its root.
"""
import json
import os
import random
from collections import Counter
from fractions import Fraction
from itertools import product

from check_certificates import HERE, REC, STATES, Table, check_growth, join


def random_tree(leaves, rng):
    """Random shape by successive insertion on a uniformly chosen edge."""
    t = leaves[0]
    for x in leaves[1:]:
        t = insert(t, x, rng.randrange(2 * size(t) - 1))
    return t


def size(t):
    return 1 if isinstance(t, int) else size(t[0]) + size(t[1])


def insert(t, x, e):
    if e == 0:
        return (t, x)
    n = 2 * size(t[0]) - 1
    return (insert(t[0], x, e - 1), t[1]) if e <= n else (t[0], insert(t[1], x, e - 1 - n))


def up(t, x, msg):
    """Outgoing messages of all subtrees (dict) and the number of changes inside t."""
    if isinstance(t, int):
        msg[t] = x[t]
        return 0
    c = up(t[0], x, msg) + up(t[1], x, msg)
    p, q = msg[t[0]], msg[t[1]]
    msg[t] = join(p, q)
    return c + ({p, q} == {"a", "b"})


def analyse(t, x):
    """changes, u, d of the unrooted tree (leaf 0 + t)"""
    msg = {}
    c = up(t, x, msg)
    c += {x[0], msg[t]} == {"a", "b"}
    status = Counter()

    def down(s, m):
        if isinstance(s, int):
            status["z" if m == "" else "u" if m == x[s] else "d"] += 1
        else:
            down(s[0], join(m, msg[s[1]]))
            down(s[1], join(m, msg[s[0]]))
    down(t, x[0])
    status["z" if msg[t] == "" else "u" if msg[t] == x[0] else "d"] += 1
    return c, status["u"], status["d"]


def splits(t, n):
    out, full = set(), frozenset(range(n))

    def go(s):
        r = frozenset([s]) if isinstance(s, int) else go(s[0]) | go(s[1])
        out.add(min(r, full - r, key=lambda y: (len(y), sorted(y))))
        return r
    go(t)
    return out


def flip(x, i):
    return x[:i] + ({"a": "b", "b": "a"}[x[i]],) + x[i + 1:]


def test_status(rng):
    """Status u/d/z of a leaf is the effect +1/-1/0 of recolouring it."""
    for _ in range(300):
        n = rng.randrange(4, 25)
        t = random_tree(list(range(1, n)), rng)
        x = tuple(rng.choice("ab") for _ in range(n))
        c, u, d = analyse(t, x)
        diff = Counter(analyse(t, flip(x, i))[0] - c for i in range(n))
        assert diff[1] == u and diff[-1] == d and set(diff) <= {-1, 0, 1}
    print("status = effect of recolouring: 300 trees and characters")


def poly_states(t, kind):
    """The five state sums as polynomials: Counter {(changes, number of leaves of status kind): count}."""
    if isinstance(t, int):
        one = Counter({(0, 1): 1})
        return [one if kind == "u" else Counter({(0, 0): 1}), one if kind == "d" else Counter({(0, 0): 1}), Counter(), Counter({(0, 0): 1}), Counter()]
    A, B = poly_states(t[0], kind), poly_states(t[1], kind)
    out = []
    for rows in REC:
        c = Counter()
        for ch, s1, s2 in rows:
            for (c1, m1), v1 in A[s1].items():
                for (c2, m2), v2 in B[s2].items():
                    c[c1 + c2 + ch, m1 + m2] += v1 * v2
        out.append(c)
    return out


def joint(t, kind):
    """Joint distribution of (changes, u) or (changes, d) for the unrooted tree."""
    aa, ab, az, _, _ = poly_states(t, kind)
    out = Counter()
    for (c, m), v in aa.items():
        out[c, m + (kind == "u")] += 2 * v
    for (c, m), v in ab.items():
        out[c + 1, m + (kind == "d")] += 2 * v
    for (c, m), v in az.items():
        out[c, m] += 2 * v
    return out


def comb_tree(leaves):
    t = leaves[0]
    for x in leaves[1:]:
        t = (t, x)
    return t


def balanced(leaves):
    return leaves[0] if len(leaves) == 1 else (balanced(leaves[:len(leaves) // 2]), balanced(leaves[len(leaves) // 2:]))


def cherries(leaves):
    c = [(leaves[i], leaves[i + 1]) for i in range(0, len(leaves) - 1, 2)] + ([leaves[-1]] if len(leaves) % 2 else [])
    return comb_tree(c)


def test_growth(data, rng):
    """Recursion against brute force; then the counting lemma against exact sums."""
    for _ in range(12):
        n = rng.randrange(4, 11)
        t = random_tree(list(range(1, n)), rng)
        brute = {"u": Counter(), "d": Counter()}
        for x in product("ab", repeat=n):
            c, u, d = analyse(t, x)
            brute["u"][c, u] += 1
            brute["d"][c, d] += 1
        assert all(+joint(t, k) == brute[k] for k in "ud")
    trees = []
    for n in (4, 5, 6, 7, 8, 9, 12, 20, 40):
        L = list(range(1, n))
        trees += [(n, f(L)) for f in (comb_tree, balanced, cherries)] + [(n, random_tree(L, rng)) for _ in range(3)]
    closest = 0
    dist = [(n, {k: joint(t, k) for k in "ud"}) for n, t in trees]
    for c in data["growth"]:
        z, w, G, const = check_growth(c)
        for n, D in dist:
            s = sum(v * z ** a * w ** m for (a, m), v in D[c["kind"]].items())
            assert s <= const * G ** (n - 1)
            closest = max(closest, float(s / (const * G ** (n - 1))))
    print("recursion = brute force: 12 trees; counting lemma: %d trees x %d certificates, largest quotient %.3f" % (len(trees), len(data["growth"]), closest))


def all_data(t, n):
    return {x: analyse(t, x) for x in product("ab", repeat=n)}


def test_balance(data, rng):
    """The flow argument with its actual losses, and the monotonicity of c_j, on pairs of trees with thresholds U, D."""
    tables = [Table(t) for t in data["tables"]]
    pairs = 0
    for _ in range(60):
        n = rng.randrange(8, 11)
        T, S = (random_tree(list(range(1, n)), rng) for _ in range(2))
        if splits(T, n) == splits(S, n):
            continue
        dT, dS = all_data(T, n), all_data(S, n)
        for tab in rng.sample(tables, 2):
            for k in (2, 3):
                U = rng.randrange(2, 6)
                D = tab.q * U
                val = lambda which, x: Fraction(tab.value(which, dT[x][0] - k, dS[x][0] - k)[0], tab.Q)
                loss = Fraction(0)
                for which, own in ((0, dT), (1, dS)):
                    get, top = Counter(), Counter()
                    for x in own:
                        v = val(which, x)
                        if not v:
                            continue
                        if own[x][1] < U:
                            loss += v
                            continue
                        ups = [y for y in (flip(x, i) for i in range(n)) if own[y][0] == own[x][0] + 1]
                        assert len(ups) == own[x][1]
                        for y in ups:
                            get[y] += v / len(ups)
                            top[y] = max(top[y], v)
                    for y, g in get.items():
                        assert g <= Fraction(own[y][2], U) * top[y]
                        if own[y][2] > D:
                            loss += Fraction(own[y][2], U) * top[y]
                gain = sum(dS[x][0] - k for x in dT if dT[x][0] == k)
                c = lambda j: sum(dT[x][0] <= j < dS[x][0] for x in dT)
                assert c(k - 1) == sum(dS[x][0] <= k - 1 < dT[x][0] for x in dT)
                assert gain >= Fraction(tab.eps, tab.Q) * c(k - 1) - loss
                # c_{j-1} <= (1+q^e) c_j + loss, S-flow with weights q^(s-j), s-j < e
                j, e = k, 3
                loss = Fraction(0)
                for x in dT:
                    f = dS[x][0] - j
                    if dT[x][0] < j <= dS[x][0] and f < e and dS[x][1] < U:
                        loss += tab.q ** f
                for y in dT:
                    f = dS[y][0] - j - 1
                    if dS[y][2] > D and 0 <= f < e:
                        loss += Fraction(dS[y][2], U) * tab.q ** f
                assert c(j - 1) <= (1 + tab.q ** e) * c(j) + loss
                pairs += 1
    print("balance with losses and monotonicity: %d cases" % pairs)


def test_messages():
    """Y(c+1) <= 2 X(c): colourings with message * and cost c+1 against coloured message and cost c."""
    X, Y = Counter({0: 1}), Counter()
    for m in range(2, 200):
        X, Y = X + Y, Counter({c + 1: 2 * v for c, v in X.items()})
        assert all(v <= 2 * X[c - 1] for c, v in Y.items()) and 0 not in Y
    print("Y(c+1) <= 2X(c): up to 199 leaves")


def test_window(rng):
    """The four recolourings of (B1, B2) always contain one with t != s, and |A_j| <= 512 #{t != s, j-7 <= s <= j+4}."""
    checked = 0
    for _ in range(4000):
        p = rng.randrange(2, 7)
        msgs = [rng.choice(["a", "b", ""]) for _ in range(p)]
        msgs[0], msgs[1], msgs[-1] = ("a", "b", "b")
        rest = rng.choice(["a", "b", ""])
        t, s = {}, {}
        for b1, b2 in product("ab", repeat=2):
            t[b1, b2] = ({b1, b2} == {"a", "b"}) + ({join(b1, b2), rest} == {"a", "b"})
            m, cost = b1, 0
            for r in msgs:
                cost += {m, r} == {"a", "b"}
                m = join(m, r)
            s[b1, b2] = cost + ({m, b2} == {"a", "b"})
        assert len({t[x] - s[x] for x in t}) > 1      # so t = s + const is impossible, whatever the common part costs
        checked += 1
    cases = 0
    for _ in range(12):
        n = rng.randrange(7, 11)
        T, S = (random_tree(list(range(1, n)), rng) for _ in range(2))
        if splits(T, n) == splits(S, n):
            continue
        dT, dS = all_data(T, n), all_data(S, n)
        for j in range(0, n // 2 + 1):
            assert sum(v[0] == j for v in dS.values()) <= 512 * sum(dT[x][0] != dS[x][0] and j - 7 <= dS[x][0] <= j + 4 for x in dT)
            cases += 1
    print("cherry argument: %d message patterns; window inequality: %d cases" % (checked, cases))


def main():
    rng = random.Random(6)
    with open(os.path.join(HERE, "certificates.json")) as f:
        data = json.load(f)
    test_status(rng)
    test_messages()
    test_window(rng)
    test_growth(data, rng)
    test_balance(data, rng)


if __name__ == "__main__":
    main()
