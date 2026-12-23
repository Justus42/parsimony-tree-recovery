"""Checks of the programs against direct counting, and controls that must fail (BEWEIS.md, section 7)."""
import itertools
import os
import random
import sys
import time

from bounds import INNER, OUTER
from functional import F, HERE, LETTERS, STARTS, ZERO, bound, certify, holds_on_start, pull
from certify import ladd, laurent, lmul
from model import X, add, apply, evaluate, join_block, mul, op, triple
from nonneg import U, prove

BY_NAME = {l[0]: l for l in LETTERS}
rng = random.Random(5)


# ---------- the pair as two trees, all colourings counted ----------
class Leaves:
    def __init__(self):
        self.n = 0

    def block(self, d):
        if d == 1:
            self.n += 1
            return self.n - 1
        k = rng.randint(1, d - 1)
        return (self.block(k), self.block(d - k))


def build(start, word, e):
    """trees T, S: first exchange with blocks `start`, then the letters, then a block of e leaves"""
    L = Leaves()
    a, b, c = (L.block(d) for d in start)
    T, S = ((a, b), c), ((a, c), b)
    for name in word:
        sizes = [int(ch) for ch in name if ch.isdigit()]
        B = [L.block(d) for d in sizes]
        kind = name[0]
        if kind == 'A':
            T, S = ((T, B[0]), B[1]), ((S, B[1]), B[0])
        elif kind == 'B':
            T, S = ((B[0], T), B[1]), ((B[0], B[1]), S)
        elif kind == 'C':
            T, S = ((B[0], B[1]), T), ((B[0], S), B[1])
        elif kind == 'N':
            T, S = (T, ((B[0], B[1]), B[2])), (S, ((B[0], B[2]), B[1]))
        else:
            T, S = (T, B[0]), (S, B[0])
    B = L.block(e)
    return (T, B), (S, B), L.n


def counted_delta(T, S, n):
    d = [0] * (n + 1)
    for x in itertools.product((1, -1), repeat=n - 1):
        x = (1,) + x
        t, s = evaluate(T, x)[1], evaluate(S, x)[1]
        d[t] += 2 * (s - t)
    while d and d[-1] == 0:
        d.pop()
    return d


# ---------- the same number from the states (sum formula) ----------
def step(name, v):
    """the state after a letter, computed here from the 5x5 maps; and its number of leaves"""
    s = [int(ch) for ch in name if ch.isdigit()]
    M = {'A': lambda: op(((0, 1), 2), ((0, 2), 1), 0, (None, blk(s[0]), blk(s[1]))),
         'B': lambda: op(((0, 1), 2), ((0, 2), 1), 1, (blk(s[0]), None, blk(s[1]))),
         'C': lambda: op(((0, 1), 2), ((0, 2), 1), 2, (blk(s[0]), blk(s[1]), None)),
         'N': lambda: op((0, 1), (0, 1), 0, (None, triple(*s)))}.get(name[0], lambda: join_block(s[0]))()
    return apply(M, v), sum(s)


def blk(d):
    from model import block
    return block(d)


def summed_R(start, word, e):
    sizes = [sum(int(ch) for ch in name if ch.isdigit()) for name in word]
    rest = [sum(sizes[i:]) + e for i in range(len(word) + 1)]         # leaves still to come
    total = mul(mul(X(start[0]), X(start[1])), mul(X(start[2]), X(rest[0])))
    v, terms = triple(*start), []
    for i, name in enumerate(word):
        if name[0] in 'ABC':
            b, c = int(name[1]), int(name[2])
            P = add(add(v[0], v[2], -1), v[3], -1)
            terms.append(mul(mul(X(b), X(c)), mul(X(rest[i + 1]), P)))
        elif name[0] == 'N':
            U_ = apply(join_block(rest[i + 1]), v)                    # state merged with the onward arm
            P = add(add(U_[0], U_[2], -1), U_[3], -1)
            terms.append(mul(mul(X(int(name[1])), X(int(name[2]))), mul(X(int(name[3])), P)))
        v, _ = step(name, v)
    for t in terms:
        total = add(total, t)
    return total, terms


def from_functional(start, word, e):
    """F(e) after the word as a Laurent polynomial in u, by pulling back to the start state"""
    V = F[e]
    for name in reversed(word):
        V = pull(V, BY_NAME[name])
    v, _, n = next(s for s in STARTS if s[1] == start)
    r = laurent(mul(mul(X(start[0]), X(start[1])), mul(X(start[2]), X(V[1]))), 8 - V[1] - n)
    for L, p in zip(V[2], v):
        if L[0] and p:
            r = ladd(r, lmul(L, laurent(p, -n)))
    return r


def same(p, q):
    return not any(ladd(p, q, -1)[0].values())


def main():
    t0, good = time.time(), True

    def report(text, ok):
        nonlocal good
        good &= ok
        print('%s: %s' % (text, 'ok' if ok else 'FAILED'), flush=True)

    names = [l[0] for l in LETTERS]
    pairs = negative = inside = outside = 0
    ok1 = ok2 = ok3 = True
    while pairs < 60:
        start = tuple(rng.choice((1, 1, 2)) for _ in range(3))
        word = [rng.choice(names) for _ in range(rng.randint(1, 4))]
        e = rng.choice((1, 2))
        T, S, n = build(start, word, e)
        if n > 13 or not any(len(w) > 1 for w in word):
            continue
        pairs += 1
        delta = counted_delta(T, S, n)
        R, terms = summed_R(start, word, e)
        ok1 &= add(delta, mul([0, 2, -2], R), -1) == []
        ok2 &= same(from_functional(start, word, e), laurent(R, 8 - n))
        for k in range(1, len(delta)):
            if n >= 3 * k + 3:
                inside += 1
                ok3 &= delta[k] > 0
            else:
                outside += delta[k] < 0
    report('%d pairs: sum formula against counting all colourings' % pairs, ok1)
    report('the same pairs: F(e) pulled back through the letters', ok2)
    report('the same pairs: [z^k] Delta > 0 for n >= 3k+3 (%d values)' % inside, ok3)
    for word in itertools.product(names[2:], repeat=2):
        n = 5 + sum(int(ch) for w in word for ch in w if ch.isdigit())
        negative += any(prove(laurent(t, 8 - n)[0]) is None for t in summed_R((1, 1, 1), word, 2)[1])
    report('control: %d of 169 words of two exchanges have a negative single summand; %d negative coefficients of the '
           '60 pairs outside n >= 3k+3' % (negative, outside), negative > 0 and outside > 0)

    # long random words, all orders below 40
    bad = m = 0
    for _ in range(150):
        start = tuple(rng.choice((1, 2)) for _ in range(3))
        word = [rng.choice(names[2:]) for _ in range(rng.randint(4, 9))]
        e = rng.choice((1, 2))
        p, _ = from_functional(start, word, e)
        m += 40
        bad += sum(sum(c * U(x, k) for x, c in p.items()) <= 0 for k in range(40))
    report('150 long words of adjacent exchanges: %d coefficients of F(e), %d not positive' % (m, bad), bad == 0)

    # controls: what is false must be rejected
    third = [(b[0], None, [b[2][0], ({x: c // 3 for x, c in b[2][1][0].items()}, b[2][1][1])] + b[2][2:]) for b in OUTER]
    rejected = sum(not certify(pull(h, l), [], third)[0] for h in third for l in LETTERS)
    false = sum(not all(holds_on_start(h, s) for s in STARTS) for h in third)
    report('control: a third of the bounds OUTER: %d of 12 false on the start states, %d of %d steps rejected' % (
        false, rejected, 12 * len(LETTERS)), false > 0 and rejected > 0)
    P = ('P', None, [({2: 1}, 0), ZERO, ({2: -1}, 0), ({2: -1}, 0), ZERO])       # P(U) >= 0 for a single summand: false
    r = [certify(pull(P, l), [], INNER)[0] for l in LETTERS]
    f = [all(holds_on_start(pull(P, l), s) for s in STARTS) for l in LETTERS]
    report('control: P >= 0 after one letter: false for %d letters, "proved" for none of these' % f.count(False),
           f.count(False) > 0 and not any(a and not b for a, b in zip(r, f)))
    print('%.0f s' % (time.time() - t0), file=sys.stderr)
    print('ALL OK' if good else 'FAILED')
    return good


if __name__ == '__main__':
    sys.exit(0 if main() else 1)
