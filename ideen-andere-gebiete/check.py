"""Exact checks of the statements in BERICHT.md that do not need a search. Integers and fractions only."""
import random
from fractions import Fraction
from itertools import product
from math import comb

from core import F, G, block_x, block_y, characters, fitch, in_w, leaves, r_vector, u_power

rng = random.Random(1)


def caterpillar(names):
    t = names[0]
    for x in names[1:]:
        t = (t, x)
    return t


def random_tree(items):
    items = list(items)
    while len(items) > 1:
        a = items.pop(rng.randrange(len(items)))
        b = items.pop(rng.randrange(len(items)))
        items.append((a, b))
    return items[0]


def substitute(tree, blocks):
    return blocks[tree] if isinstance(tree, int) else (substitute(tree[0], blocks), substitute(tree[1], blocks))


def lengths(T, S):
    names = sorted(leaves(T))
    return [(fitch(T, c)[1], fitch(S, c)[1]) for c in characters(names)]


def formula():
    """u_power really gives u: check u^2 = 1 + 2 w u^3 and u^a u^b = u^(a+b)."""
    K = 12
    for e in (-9, -3, 1, 5):
        a, b = [u_power(e, i) for i in range(K)], [u_power(2, i) for i in range(K)]
        both = [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(K)]
        assert both == [u_power(e + 2, i) for i in range(K)]
        assert both == [a[k] + (2 * u_power(e + 3, k - 1) if k else 0) for k in range(K)]
    print("u_power: ok")


def conjecture_link():
    """[z^k] sum z^t (s-t) = 2 [w^(k-1)] F u^(n-3k-3), and control n = 8, k = 2 (T loses, n = 3k + 2)."""
    for n in (6, 7, 8, 9):
        for _ in range(6):
            T, S = random_tree(range(n)), random_tree(range(n))
            r = r_vector(T, S)
            pairs = lengths(T, S)
            for k in range(1, n // 2 + 1):
                left = 2 * sum(s - t for t, s in pairs if t == k)
                assert left == 2 * in_w(r, 5 - 3 * k, k - 1)
    pair = (((0, 1), (2, 3)), ((4, 5), (6, 7))), (((0, 1), (4, 5)), ((2, 3), (6, 7)))
    r = r_vector(*pair)
    print("link to the conjecture: ok; control n = 8, pair (2,2,2,2): r =", r, "D_2 =", r[1] - r[0])


def blocks_lemma():
    """u^(2-d) X_d and u^(-d) Y_d have nonnegative w-coefficients, and the recursion used in the proof."""
    K = 14
    hat = {d: [in_w(block_x(d), 2 - d, i) for i in range(K)] for d in range(1, 30)}
    for d in range(1, 30):
        assert min(hat[d]) > 0 or (d == 2 and hat[d] == [1] + [0] * (K - 1))
        if d >= 4:
            assert all(hat[d][i] == hat[d - 2][i] + (2 * hat[d - 3][i - 1] if i else 0) for i in range(K))
        y = [in_w(block_y(d), -d, i) for i in range(K)]
        assert min(y) >= 0
        if d >= 2:
            assert all(y[i] == (2 * hat[d - 1][i - 1] if i else 0) for i in range(K))
    print("block lemma up to 29 leaves: ok; X^_4 =", [str(x) for x in hat[4][:5]], "X^_5 =", [str(x) for x in hat[5][:5]])


def theorem_blocks():
    """m common blocks: [w^K] F u^(2m-8) >= 0; T wins for n >= 3k + 2m - 5."""
    done, control = 0, 0
    while done < 150:
        m = rng.randrange(4, 8)
        T, S = random_tree(range(m)), random_tree(range(m))
        blocks, start = {}, 0
        for i in range(m):
            d = rng.choice((1, 1, 2, 2, 3, 4))
            blocks[i] = random_tree(range(start, start + d))
            start += d
        if start > 12:
            continue
        r = r_vector(substitute(T, blocks), substitute(S, blocks))
        if not any(r):
            continue
        done += 1
        assert all(in_w(r, 2 * m - start, K) >= 0 for K in range(25))
        control += any(in_w(r, -start, K) < 0 for K in range(25))  # u^(-8) F: must fail somewhere
        for k in range(1, (start + 5 - 2 * m) // 3 + 1):
            assert r[k - 1] - (r[k - 2] if k > 1 else 0) > 0
    print(f"theorem on m common blocks: {done} pairs ok; control exponent fails for {control}")


def limit_and_symmetry():
    """limit of G_K is a positive multiple of 3R'(1)-(n-8)R(1); symmetric form of M."""
    for n in (8, 9, 10, 11):
        for _ in range(8):
            T, S = random_tree(range(n)), random_tree(range(n))
            r = r_vector(T, S)
            if not any(r):
                continue
            M = sum((3 * j + 8 - n) * c for j, c in enumerate(r))
            limit = float(M) * 3 ** ((10 - 2 * n) / 2) / (n - 2)
            assert abs(float(G(r, n, 3000)) - limit) < 0.02 * (abs(limit) + 1e-3 * r[0])
            pairs = lengths(T, S)
            w2 = sum((s - t) ** 2 for t, s in pairs)
            w3 = sum((s - t) ** 3 for t, s in pairs)
            m2 = sum(Fraction(s + t, 2) * (s - t) ** 2 for t, s in pairs)
            assert M == Fraction(3, 2) * (m2 - Fraction(2 * n - 7, 6) * w2 - Fraction(w3, 6))
    print("limit of G_K and symmetric form of M: ok")


def fallen_shapes():
    """Counterexamples to shape statements; r recomputed from the trees by plain counting."""
    T = (((((((1, 2), 3), 4), 5), 6), 7), 8), 9
    S = ((((1, 3), 2), 8), ((4, 5), 6)), 7
    r = r_vector(T, (S, 9))
    print("only real roots: r =", r, "discriminant =", r[1] ** 2 - 4 * r[0] * r[2])
    T = (((1, (5, 7)), 2), (3, ((4, 9), (6, 8)))), 10
    S = (((1, (5, 7)), 2), ((3, (4, 9)), (6, 8))), 10
    r = r_vector(T, S)
    print("F_K/[w^K]u unimodal: r =", r, "values", [round(float(G(r, 10, K, 1)), 4) for K in range(8)])
    T = 12, (11, (((((((((10, (1, 9)), 2), 3), 6), 8), 4), 7), 5)))
    S = 12, (9, (((5, 11), (10, 1)), ((7, 4), (3, (2, (8, 6))))))
    r = r_vector(T, S)
    print("F_K/[w^K]u^4 unimodal: r =", r, "values", [round(float(G(r, 12, K, 4)), 3) for K in range(6)])

    n = 9
    T = caterpillar(range(n))
    count = [0] * (n // 2 + 1)
    for t, _ in lengths(T, T):
        count[t] += 1
    for order in ((0, 1, 2, 3, 4, 6, 5, 7, 8), (0, 1, 2, 3, 5, 4, 6, 7, 8), (0, 2, 1, 3, 4, 5, 6, 7, 8)):
        S = caterpillar(order)
        r = r_vector(T, S)
        gain = [Fraction(0)] + [Fraction(r[k - 1] - (r[k - 2] if k > 1 else 0), count[k]) for k in range(1, len(count))]
        print("mean of s-t by t, n = 9: r =", r, "means", [str(x) for x in gain])


def truncated_binomials():
    """r_j = C(n-5,j) 2^j for j <= J satisfies (R) with equality; V holds exactly for J >= (n-6)/3."""
    for n in (8, 9, 12, 15, 20):
        good = []
        for J in range(0, n // 2):
            r = [comb(n - 5, j) * 2**j for j in range(J + 1)]
            g = [G(r, n, K) for K in range(80)]
            if all(b <= a for a, b in zip(g, g[1:])):
                good.append(J)
        print(f"truncated binomials n = {n}: V (K < 80) holds for J in {good}, (n-6)/3 = {(n - 6) / 3:.2f}")


def leafwise():
    """Leaf by leaf form of M: a two-cycle that no correction term phi(T)-phi(S) can repair."""
    T = 5, ((3, ((6, 1), 4)), (0, 2))
    S = 5, ((3, (0, (6, 1))), (4, 2))
    q = 7
    chars = list(product((1, -1), repeat=q))

    def data(tree):
        value = [fitch(tree, dict(enumerate(c))) for c in chars]
        tau = [Fraction(c) + Fraction(abs(m), 2) for m, c in value]
        mean = sum(tau) / len(tau)
        return [m for m, _ in value], [x - mean for x in tau]

    def smooth(f):  # P: Fourier coefficient at a set A is divided by |A| + 1
        a, h = [Fraction(x) for x in f], 1
        for turn in range(2):
            h = 1
            while h < len(a):
                for i in range(0, len(a), 2 * h):
                    for j in range(i, i + h):
                        a[j], a[j + h] = a[j] + a[j + h], a[j] - a[j + h]
                h *= 2
            if turn == 0:
                a = [x / (bin(i).count("1") + 1) for i, x in enumerate(a)]
        return [x / len(a) for x in a]

    m, tau = data(T)
    M, sigma = data(S)
    D = smooth([a - b for a, b in zip(m, M)])
    need = -sum((x * a - y * b) * d for x, a, y, b, d in zip(tau, m, sigma, M, D)) / sum((a - b) * d for a, b, d in zip(m, M, D))
    print("leafwise M: constant needed =", need, "=", round(float(need), 4), "> 17/18 =", round(17 / 18, 4), need > Fraction(17, 18))


if __name__ == "__main__":
    for test in (formula, conjecture_link, blocks_lemma, theorem_blocks, limit_and_symmetry, fallen_shapes, truncated_binomials, leafwise):
        test()
