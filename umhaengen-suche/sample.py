"""sample.py M K COUNT SEED [BIG]   random input lines for anneal at n = 3K+3 (or K = inf:<x>)

Random tree on M blocks. Sizes 1 and 2 at random with sum n if possible, otherwise the excess is put on up
to BIG (default 1) random blocks. In the limit: sizes 1, 2 and one infinite block. N0=<d> as sixth argument shifts n."""
import random
import sys

M, K, COUNT, rng = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]), random.Random(int(sys.argv[4]))
BIG = int(sys.argv[5]) if len(sys.argv) > 5 else 1
SHIFT = int(sys.argv[6]) if len(sys.argv) > 6 else 0


def size(t):
    return 1 if isinstance(t, int) else 1 + size(t[0]) + size(t[1])


def add(t, x, e):
    if e == 0:
        return (t, x)
    return (add(t[0], x, e - 1), t[1]) if e <= size(t[0]) else (t[0], add(t[1], x, e - 1 - size(t[0])))


for _ in range(COUNT):
    t = (0, 1)
    for x in range(2, M):
        t = add(t, x, rng.randrange(size(t)))
    if K.startswith("inf"):
        z = [rng.choice((1, 2, 2)) for _ in range(M)]
        z[rng.randrange(M)] = 0
    else:
        n = 3 * int(K) + 3 + SHIFT
        assert n >= M
        if n <= 2 * M:
            two = set(rng.sample(range(M), n - M))
            z = [2 if i in two else 1 for i in range(M)]
        else:
            z = [2] * M
            big = rng.sample(range(M), BIG)
            for i in range(n - 2 * M):
                z[rng.choice(big)] += 1
    print(K, ",".join(map(str, z)), str(t).replace(" ", ""))
