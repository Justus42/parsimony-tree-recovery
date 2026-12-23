"""Exact checks (integers and fractions) that the noise path F falls below 0 for NNI pairs.
A pair is given by four blocks a, b, c, d:  T = ((a,b),(c,d)),  S = ((a,c),(b,d)).
Two methods without common code:
  path_formula    C_2 by the product formula of rauschweg/BERICHT.md, section 2 (weights along paths)
  noise_at        F(r) for one rational r by a recursion over joint messages of x and its noisy copy x'.
                  No Walsh transform, no product formula.
usage: exact.py [K]      controls, the hit n = 33, the edge table for k = 5..K (default 60)
       exact.py big      n = 5005 = 3.25 k, k = 1540, path formula only, about 4 minutes"""
import itertools
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb

HITS = {  # (n, k): blocks as nested tuples of 1s
    (33, 10): ("(1,1)", "(((1,1),((1,1),(1,1))),(((1,1),(1,1)),((1,1),(1,1))))", "(1,1)",
               "(((1,1),((1,1),(1,(1,1)))),(((1,1),(1,1)),((1,1),(1,1))))"),
}


def size(t):
    return 1 if t == 1 else size(t[0]) + size(t[1])


# ---------- method 1: product formula ----------
def mul(a, b, top):
    """product of integer polynomials, cut after z^top (packed into one big integer)"""
    if not a or not b:
        return []
    bits = max(a).bit_length() + max(b).bit_length() + 12
    x = sum(v << (bits * i) for i, v in enumerate(a)) * sum(v << (bits * i) for i, v in enumerate(b))
    mask = (1 << bits) - 1
    out = []
    while x and len(out) <= top:
        out.append(x & mask)
        x >>= bits
    return out


def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    return [v + (b[i] if i < len(b) else 0) for i, v in enumerate(a)]


@lru_cache(None)
def g(m):
    """colourings of a rooted tree with m leaves and message +1 or 0, by length (depends on m only):
    g_1 = 1, g_2 = 1 + 2z, g_{m+1} = g_m + 2z g_{m-1}"""
    return [comb(m - j, j) << j for j in range(m // 2 + 1)]


def lam(m):
    return Fraction(2, 3) + Fraction(1, 3) * Fraction(-1, 2)**m


def path_formula(blocks, k):
    """2^n * C_2 (a = 0)"""
    sizes = [size(b) for b in blocks]

    @lru_cache(None)
    def ends(t):
        """sum over leaves i of t of prod lam * prod g along the path to the root of t: (denominator, integer poly)"""
        if t == 1:
            return 1, [1]
        parts = []
        for x, y in (t, t[::-1]):
            den, p = ends(x)
            fr = lam(size(y))
            parts.append((den * fr.denominator, fr.numerator, mul(p, g(size(y)), k)))
        den = parts[0][0] * parts[1][0]
        return den, add([v * parts[0][1] * parts[1][0] for v in parts[0][2]],
                        [v * parts[1][1] * parts[0][0] for v in parts[1][2]])

    total = Fraction(0)
    # leaves in one common block have the same path sizes in T and S, so only pairs in different blocks count
    for i, j in itertools.combinations(range(4), 2):
        others = [x for x in range(4) if x not in (i, j)]

        def side(cherries):
            if any({i, j} == set(c) for c in cherries):
                return [sizes[others[0]] + sizes[others[1]]]
            return [sizes[x] for x in others]

        t_side, s_side = side([(0, 1), (2, 3)]), side([(0, 2), (1, 3)])
        diff = Fraction(1)
        for m in t_side:
            diff *= lam(m)
        other = Fraction(1)
        for m in s_side:
            other *= lam(m)
        diff -= other
        (d1, p1), (d2, p2) = ends(blocks[i]), ends(blocks[j])
        poly = mul(p1, p2, k)
        for m in t_side:
            poly = mul(poly, g(m), k)
        coef = lambda e: poly[e] if 0 <= e < len(poly) else 0
        total += diff * (coef(k) - coef(k - 1)) / (d1 * d2)  # 2(1-z) * 1/2
    return total


# ---------- method 2: joint messages ----------
def sgn(x):
    return (x > 0) - (x < 0)


def noise_at(blocks, k, r):
    """F(r) = sum_x [t(x) = k] E[(s - t)(x')], exact"""
    r = Fraction(r)
    keep, flip = r.denominator + r.numerator, r.denominator - r.numerator  # over 2 * denominator
    n = sum(size(b) for b in blocks)

    def join(A, B):
        out = {}
        for (a, a2), p in A.items():
            for (b, b2), q in B.items():
                key = sgn(a + b), sgn(a2 + b2)
                val = mul(p, q, k)
                if a * b == -1:
                    val = [0] + val[:k]
                out[key] = add(out.get(key, []), val)
        return out

    @lru_cache(None)
    def block(t):
        if t == 1:
            return {(1, 1): [keep], (-1, -1): [keep], (1, -1): [flip], (-1, 1): [flip]}
        return join(block(t[0]), block(t[1]))

    def quartet(p, q, u, v):
        return (p * q == -1) + (u * v == -1) + (sgn(p + q) * sgn(u + v) == -1)

    # last step: T side needs the message of x only, W(x') needs the four block messages of x'
    def pair(A, B):
        out = {}
        for (a, a2), p in A.items():
            for (b, b2), q in B.items():
                val = mul(p, q, k)
                if a * b == -1:
                    val = [0] + val[:k]
                key = sgn(a + b), a2, b2
                out[key] = add(out.get(key, []), val)
        return out

    X, Y = pair(block(blocks[0]), block(blocks[1])), pair(block(blocks[2]), block(blocks[3]))
    total = 0
    for (m, a, b), p in X.items():
        for (o, c, d), q in Y.items():
            w = quartet(a, c, b, d) - quartet(a, b, c, d)
            if w:
                e = k - (m * o == -1)
                total += w * sum(p[i] * q[e - i] for i in range(len(p)) if 0 <= e - i < len(q))
    return Fraction(total, (2 * r.denominator)**n)


# ---------- controls ----------
def control():
    """n = 9 and 10 against plain enumeration of x and x'"""
    def length(t, x):
        if isinstance(t, int):
            return x[t], 0
        (a, p), (b, q) = length(t[0], x), length(t[1], x)
        return sgn(a + b), p + q + (a * b == -1)

    def label(t, it):
        return next(it) if t == 1 else (label(t[0], it), label(t[1], it))

    for blocks, k in (((1, (1, 1), (1, 1), (1, (1, (1, 1)))), 2), (((1, 1), (1, (1, 1)), 1, ((1, 1), (1, 1))), 2)):
        n = sum(map(size, blocks))
        it = iter(range(n))
        a, b, c, d = (label(t, it) for t in blocks)
        X = list(itertools.product((1, -1), repeat=n))
        t = [length(((a, b), (c, d)), x)[1] for x in X]
        W = [length(((a, c), (b, d)), x)[1] - u for x, u in zip(X, t)]
        A = [x for x, u in zip(X, t) if u == k]
        c2 = sum(sum(x[i] * x[j] for x in A) * sum(w * x[i] * x[j] for x, w in zip(X, W))
                 for i in range(n) for j in range(i))
        assert Fraction(c2, 2**n) == path_formula(blocks, k)
        r = Fraction(1, 3)
        F = sum(Fraction(2**sum(p == q for p, q in zip(x, y)), 3**n) * w for x in A for y, w in zip(X, W) if w)
        assert F == noise_at(blocks, k, r)
        # small r: F(r) = 2^n C_2 r^2 + O(r^4) (odd parts vanish)
        e = Fraction(1, 10**6)
        assert abs(noise_at(blocks, k, e) / e**2 - path_formula(blocks, k)) < Fraction(1, 10**6)
    print("control: both methods agree with plain enumeration (n = 9, 10)")


def balanced(m):
    return 1 if m == 1 else (balanced(m // 2), balanced(m - m // 2))


def cherries(m):
    """balanced tree whose leaves are cherries (one triple if m is odd)"""
    def rec(c, odd):
        if c == 1:
            return (1, (1, 1)) if odd else (1, 1)
        return rec(c // 2, False), rec(c - c // 2, odd)
    return rec(m // 2, m % 2 == 1)


def big():
    n, k = 5005, 1540
    b = (n - 4) // 2
    c2 = path_formula(((1, 1), balanced(b), (1, 1), balanced(n - 4 - b)), k)
    print(f"n={n} k={k}, a = c = cherry, b, d balanced with {b} and {n - 4 - b} leaves: C_2 {'<' if c2 < 0 else '>='} 0 (exact)")


def main():
    if sys.argv[1:] == ["big"]:
        return big()
    control()
    for (n, k), text in HITS.items():
        blocks = tuple(eval(t) for t in text)
        assert sum(map(size, blocks)) == n
        c2 = path_formula(blocks, k)
        F = {r: noise_at(blocks, k, r) for r in (Fraction(1, 20), Fraction(1, 10), Fraction(1))}
        print(f"n={n} k={k}: C_2 * 4^n = {c2 * 2**n},", ", ".join(f"F({r}) = {float(v):.6g}" for r, v in F.items()))
        assert c2 < 0 and F[Fraction(1, 20)] < 0 < F[1]
    b = tuple(cherries(m) for m in (2, 149, 2, 150))
    lead = noise_at(b, 100, 1)
    print("n=303 k=100, exact F(r)/F(1):", ", ".join(f"r={r}: {float(noise_at(b, 100, r) / lead):.4f}"
                                                   for r in (Fraction(1, 2), Fraction(4, 5), Fraction(9, 10))))
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    row = []
    for k in range(5, top + 1):
        n = 3 * k + 3
        found = None
        for b in range((n - 4) // 2, max(1, (n - 4) // 2 - 4), -1):
            for shape in (cherries, balanced):
                blocks = ((1, 1), shape(b), (1, 1), shape(n - 4 - b))
                if path_formula(blocks, k) < 0:
                    r = Fraction(1, 20)
                    assert noise_at(blocks, k, r) < 0 < noise_at(blocks, k, 1)
                    found = f"{shape.__name__} {b}+{n - 4 - b}"
                    break
            if found:
                break
        row.append((k, n, found))
    print("edge n = 3k+3, pairs with F(1/20) < 0 < F(1), exact:")
    for k, n, f in row:
        print(f"  k={k} n={n}: {f or 'none in this family'}")


if __name__ == "__main__":
    main()
