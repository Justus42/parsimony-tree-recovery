"""The third pair on six blocks that batch.cpp refuses for n >= 3k + 2 (line 5 of the own list): exact values at n = 3k + 2 with one large block
and all others of size 2.  usage: control_6_blocks.py own_6.txt"""
import itertools
import sys

Z = 2 ** 300                                   # polynomials packed into one integer


def parse(tokens):
    x = next(tokens)
    return (parse(tokens), parse(tokens)) if x == "*" else int(x)


def fitch(u, msg):
    if isinstance(u, int):
        return msg[u], 0
    (a, c), (b, d) = fitch(u[0], msg), fitch(u[1], msg)
    return (a & b, c + d) if a & b else (a | b, c + d + 1)


def messages(d):
    x, y = 1, 0
    for _ in range(d - 1):
        x, y = x + y, 2 * Z * x
    return x, y


def delta(T, S, d, k):
    total = 0
    for msg in itertools.product((1, 2, 3), repeat=len(d)):
        a, b = fitch(T, msg)[1], fitch(S, msg)[1]
        if a != b:
            v = (b - a) * Z ** a
            for i, s in enumerate(msg):
                v *= messages(d[i])[s == 3]
            total += v
    total += sum(Z // 2 * Z ** i for i in range(k + 1))
    return total // Z ** k % Z - Z // 2


line = open(sys.argv[1]).read().splitlines()[4]
T, S = ((0, parse(iter(x.split()))) for x in line.split("|"))
for k in range(4, 13):
    print(f"k = {k}, n = {3 * k + 2}: least value {min(delta(T, S, [3 * k - 8 if i == j else 2 for i in range(6)], k) for j in range(6))}")
