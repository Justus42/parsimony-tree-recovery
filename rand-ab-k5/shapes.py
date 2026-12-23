"""shapes.py N [COUNT SEED]   all unrooted binary tree shapes on N leaves (or COUNT random ones), one nested tree per line"""
import random
import sys
from functools import lru_cache

sys.setrecursionlimit(10000)


@lru_cache(None)
def rooted(n):
    """Rooted shapes as canonical nested tuples, () = leaf."""
    if n == 1:
        return [()]
    out = []
    for a in range(1, n // 2 + 1):
        A, B = rooted(a), rooted(n - a)
        for i, x in enumerate(A):
            for j, y in enumerate(B):
                if a < n - a or j >= i:
                    out.append((x, y))
    return out


def size(t):
    return 1 if t == () else size(t[0]) + size(t[1])


def unrooted(n):
    """Centroid decomposition: an edge splitting n/2 | n/2, or a node with three parts all < n/2."""
    if n % 2 == 0:
        A = rooted(n // 2)
        for i, x in enumerate(A):
            for y in A[i:]:
                yield (x, y)
    for a in range(1, n // 3 + 1):
        for b in range(a, (n - a) // 2 + 1):
            c = n - a - b
            if 2 * c >= n:
                continue
            for i, x in enumerate(rooted(a)):
                for j, y in enumerate(rooted(b)):
                    if a == b and j < i:
                        continue
                    for l, z in enumerate(rooted(c)):
                        if b == c and l < j:
                            continue
                        yield (x, (y, z))


def label(t):
    c = [0]

    def go(u):
        if u == ():
            c[0] += 1
            return c[0] - 1
        return (go(u[0]), go(u[1]))
    return str(go(t)).replace(" ", "")


KNOWN = {8: 4, 9: 6, 10: 11, 11: 18, 12: 37, 13: 66, 14: 135, 15: 265, 16: 552, 17: 1132, 18: 2410, 19: 5098, 20: 11020, 21: 23846}
if __name__ == "__main__":
    n = int(sys.argv[1])
    L = list(unrooted(n))
    assert KNOWN.get(n, len(L)) == len(L), len(L)
    if len(sys.argv) > 2:
        L = random.Random(int(sys.argv[3])).sample(L, min(len(L), int(sys.argv[2])))
    print("\n".join(label(t) for t in L))
