"""Exact check of the merging induction in BEWEIS.md for pairs of trees on m blocks.  Integers only.

usage: merge_check.py pairs_m.txt [first step]      pairs as written by ../sieben-bloecke/pairs.py

A polynomial in z is a tuple of integers.  A function of f sizes t_1, ..., t_f >= 0 is stored as the tuple of its
2^f values at t in {0,1}^f (bit i of the index is t_i); all other values follow from g(t) = g(t-1) + 2z g(t-2).
claim(F, f, n0) proves: [z^k] F(t) > 0 for all t and all k >= 1 with n0 + sum(t) >= 3k + 3, and >= 0 for k = 0.
"""
import functools
import itertools
import sys
from math import comb

LOSS = {1: 1.0, 2: 0.4, 3: 0.15}      # heuristic choice of r only, no influence on correctness
BUDGET = 3.3


# ---------- polynomials ----------
def add(a, b, c=1, s=0):
    """a + c z^s b"""
    r = list(a) + [0] * max(0, len(b) + s - len(a))
    for i, x in enumerate(b):
        r[i + s] += c * x
    while r and r[-1] == 0:
        r.pop()
    return tuple(r)


# ---------- the pair of trees ----------
def parse(line):
    out = []
    for part in line.split("|"):
        st = []
        for x in map(int, part.split()):
            if x == -1:
                b, a = st.pop(), st.pop()
                st.append((a, b))
            else:
                st.append(x)
        out.append(st[0])
    return out


def cost(tree, msg):
    """Fitch: messages 1, 2 (colours) and 0 (neutral); returns the number of changes"""
    def rec(u):
        if isinstance(u, int):
            return msg[u], 0
        (a, x), (b, y) = rec(u[0]), rec(u[1])
        if a and b and a != b:
            return 0, x + y + 1
        return a or b, x + y
    return rec(tree)[1]


def start(T, S, m):
    """values of Delta at block sizes 1 (index bit 0) and 2 (index bit 1)"""
    colour = {}                                   # set of blocks with a colour -> polynomial
    for msg in itertools.product((0, 1, 2), repeat=m):
        a, b = cost(T, msg), cost(S, msg)
        if a != b:
            M = sum(1 << i for i in range(m) if msg[i])
            colour[M] = add(colour.get(M, ()), (b - a,), 1, a)
    F = []
    for eps in range(1 << m):                     # size 1: (1,1,0), size 2: (1,1,2z)
        p = ()
        for M, q in colour.items():
            rest = ((1 << m) - 1) & ~M
            if rest & ~eps == 0:
                c = bin(rest).count("1")
                p = add(p, q, 2 ** c, c)
        F.append(p)
    return tuple(F)


# ---------- operations on functions ----------
def shift(F, f, i):
    """t_i -> t_i + 1"""
    b = 1 << i
    return tuple(add(F[q], F[q ^ b], 2, 1) if q & b else F[q | b] for q in range(1 << f))


def shifted(F, f, i, s):
    for _ in range(s):
        F = shift(F, f, i)
    return F


def fix(F, f, i):
    """t_i = 0; the remaining variables keep their order"""
    low = (1 << i) - 1
    return tuple(F[(q >> i << (i + 1)) | (q & low)] for q in range(1 << (f - 1)))


def merge(F, f, r):
    """G(s) = F(2r, 2r + s) - (4z^2)^r F(0, s) in the first two variables; s becomes the last variable"""
    big = fix(shifted(F, f, 0, 2 * r), f, 0)      # t_0 = 2r
    big = shifted(big, f - 1, 0, 2 * r)
    small = fix(F, f, 0)
    G = [add(big[q], small[q], -4 ** r, 2 * r) for q in range(1 << (f - 1))]
    half = 1 << (f - 2)                           # move variable 0 to the end
    return tuple(G[(q << 1 | s)] for s in (0, 1) for q in range(half))


# ---------- one variable ----------
@functools.lru_cache(None)
def X(t, j):
    return 2 ** j * comb(t - 1 - j, j) if t >= 1 and 0 <= j <= t - 1 else 0


def Y(t, j):
    return int(j == 0) if t == 0 else (2 * X(t - 1, j - 1) if j >= 1 else 0)


@functools.lru_cache(None)
def normal(n0, I, k):
    """weights w with p(k) = sum w_i f_i, p = positive factor times [z^k] at t = 3k + 3 - n0; polynomials in k of degree 2I + 1"""
    a = 2 * k + 2 - n0
    b = k + 3 - n0
    w = []
    for star in (1, 0):                           # first the weights of f0 (Y_t), then those of f1 (X_t)
        for i in range(I):
            v = 2 ** (I - i)
            for q in range(1, i + 1):
                v *= a + q
            for q in range(i + star):
                v *= k - q
            for q in range(2 * i + star, 2 * I + 1):
                v *= b + q
            w.append(v)
    return w


@functools.lru_cache(None)
def newton(n0, I, k0):
    """rows of weights: forward differences p(k0), (Dp)(k0), ..., (D^(2I+1) p)(k0)"""
    rows = [normal(n0, I, k0 + i) for i in range(2 * I + 2)]
    out = []
    while rows:
        out.append(rows[0])
        rows = [[y - x for x, y in zip(u, v)] for u, v in zip(rows, rows[1:])]
    return out


def coefficient(f0, f1, t, k):
    return sum(c * Y(t, k - i) for i, c in enumerate(f0)) + sum(c * X(t, k - i) for i, c in enumerate(f1))


@functools.lru_cache(None)
def one(f0, f1, n0):
    """claim for one variable, f(t) = f0 Y_t + f1 X_t"""
    if (f0 and f0[0] < 0) or (f1 and f1[0] < 0):                       # k = 0
        return False
    for t in (0, 1):                                                   # t = 0, 1
        if any(coefficient(f0, f1, t, k) <= 0 for k in range(1, (n0 + t - 3) // 3 + 1)):
            return False
    I = max(len(f0), len(f1), 1)
    f = f0 + (0,) * (I - len(f0)) + f1 + (0,) * (I - len(f1))
    for k0 in (max(1, n0), n0 + 15, n0 + 40):                          # n = 3k + 3
        if any(coefficient(f0, f1, 3 * k + 3 - n0, k) <= 0 for k in range(max(1, (n0 + 1) // 3 - 1), k0) if 3 * k + 3 - n0 >= 2):
            return False
        d = [sum(x * y for x, y in zip(f, row)) for row in newton(n0, I, k0)]
        if d[0] > 0 and min(d) >= 0:
            return True                                                # p(k0 + u) = sum d_i C(u, i) > 0
    return False


# ---------- the induction ----------
COUNT = [0, 0]


@functools.lru_cache(None)
def claim(F, f, n0, loss=0.0):
    if f == 0:
        p = F[0] + (0,) * n0
        return p[0] >= 0 and all(p[k] > 0 for k in range(1, (n0 - 3) // 3 + 1))
    if f == 1:
        COUNT[0] += 1
        return one(F[0], F[1], n0)
    for r in range(1 if loss + f - 1 <= BUDGET else 2, 4):
        COUNT[1] += 1
        if claim(merge(F, f, r), f - 1, n0 + 4 * r, round(loss + LOSS[r], 3)):
            break                                                      # both sizes >= 2r
    else:
        return False
    for i in (0, 1):                                                   # one of the two sizes < 2r
        H = F
        for e in range(2 * r):
            if not claim(fix(H, f, i), f - 1, n0 + e, loss):
                return False
            H = shift(H, f, i)
    return True


def main():
    lines = open(sys.argv[1]).read().splitlines()
    first, step = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 2 else (0, 1)
    good = total = 0
    for line in lines[first::step]:
        T, S = parse(line)
        m = max(map(int, line.replace("|", " ").split())) + 1
        claim.cache_clear()
        one.cache_clear()
        ok = claim(start(T, S, m), m, m)
        total += 1
        good += ok
        if not ok:
            print("NOT PROVED:", line, flush=True)
    print(f"{sys.argv[1]} [{first}::{step}]: {good} of {total} pairs proved, {COUNT[0]} one-variable families, {COUNT[1]} mergers")


if __name__ == "__main__":
    main()
