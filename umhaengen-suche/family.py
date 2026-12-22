"""family.py JMAX   the ladder family, as input for "anneal eval"

T = caterpillar a1..aj X bj..b1, S = caterpillar of the cherries (a1 b1), ..., (aj bj) and X; all a, b have two
leaves. X infinite (limit k -> infinity) and X of size x with n = 4j + x = 3k + 3."""
import sys


def caterpillar(items):
    t = items[0]
    for x in items[1:]:
        t = (t, x)
    return t


for j in range(2, int(sys.argv[1]) + 1):
    a, b, X = [2 * i for i in range(j)], [2 * i + 1 for i in range(j)], 2 * j
    T, S = caterpillar(a + [X] + b[::-1]), caterpillar(list(zip(a, b)) + [X])
    for x in range(0, 5):
        if x == 0 or (4 * j + x) % 3 == 0:
            k = "inf:0" if x == 0 else (4 * j + x - 3) // 3
            print(k, ",".join(["2"] * (2 * j) + [str(x)]), str(T).replace(" ", ""), str(S).replace(" ", ""))
