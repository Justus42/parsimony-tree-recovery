"""Random spot checks far beyond direct counting: exact coefficient of z^k in Delta for n = 3k + 3, computed from the sum over all 3^m block
messages.  usage: large_k.py own_m.txt m cases seed"""
import itertools
import random
import sys

m, cases = int(sys.argv[2]), int(sys.argv[3])
rnd = random.Random(int(sys.argv[4]))
BITS = 420                                     # polynomials are packed into one integer, z = 2^BITS


def parse(tokens):
    x = next(tokens)
    return (parse(tokens), parse(tokens)) if x == "*" else int(x)


def fitch(u, msg):
    if isinstance(u, int):
        return msg[u], 0
    (a, c), (b, d) = fitch(u[0], msg), fitch(u[1], msg)
    return (a & b, c + d) if a & b else (a | b, c + d + 1)


def messages(d):
    """numbers of characters on a caterpillar with d leaves, by changes: message a, message free"""
    x, y = 1, 0
    for _ in range(d - 1):
        x, y = x + y, (x << 1 + BITS)
    return x, y


def coefficient(v, k):
    half = 1 << BITS - 1
    v += sum(half << BITS * i for i in range(k + 1))          # makes the digits up to k nonnegative
    return (v >> BITS * k & (1 << BITS) - 1) - half


lines = open(sys.argv[1]).read().splitlines()
for _ in range(cases):
    line = rnd.choice(lines)
    T, S = ((0, parse(iter(x.split()))) for x in line.split("|"))
    table = []
    for msg in itertools.product((1, 2, 3), repeat=m):
        a, b = fitch(T, msg)[1], fitch(S, msg)[1]
        if a != b:
            table.append((msg, (b - a) << BITS * a))
    for _ in range(40):
        k = rnd.randint(5, 60)
        d = [1] * m
        weights = [rnd.choice((0.02, 0.2, 1, 5)) for _ in d]
        for i in rnd.choices(range(m), weights, k=3 * k + 3 - m):
            d[i] += 1
        level = {}
        for msg, v in table:
            level[msg] = v
        for i in reversed(range(m)):                          # sum over the message of the last block first
            x, y = messages(d[i])
            new = {}
            for msg, v in level.items():
                new[msg[:-1]] = new.get(msg[:-1], 0) + v * (y if msg[-1] == 3 else x)
            level = new
        c = coefficient(level.get((), 0), k)
        assert c > 0, (line, d, k)
print(f"m={m}: {cases} random pairs, 40 random size vectors each, k = 5 to 60, n = 3k + 3: all coefficients > 0")
