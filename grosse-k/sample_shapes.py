"""sample_shapes.py M SIZES COUNT SEED   random input lines for limit_search

COUNT random trees on M blocks (leaves added one by one at random edges), sizes drawn from the
comma list SIZES (0 = infinite), at least one block infinite.
"""
import random
import sys

M, SIZES, COUNT, SEED = int(sys.argv[1]), [int(x) for x in sys.argv[2].split(",")], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(SEED)


def add(t, x):
    """Insert leaf x at a random edge of the rooted tree t."""
    size = lambda y: 1 if isinstance(y, int) else 1 + size(y[0]) + size(y[1])
    e = rng.randrange(size(t))
    if e == 0:
        return (t, x)
    if e <= size(t[0]):
        return (add_at(t[0], x, e - 1), t[1])
    return (t[0], add_at(t[1], x, e - 1 - size(t[0])))


def add_at(t, x, e):
    size = lambda y: 1 if isinstance(y, int) else 1 + size(y[0]) + size(y[1])
    if e == 0:
        return (t, x)
    if e <= size(t[0]):
        return (add_at(t[0], x, e - 1), t[1])
    return (t[0], add_at(t[1], x, e - 1 - size(t[0])))


for _ in range(COUNT):
    t = (0, 1)
    for x in range(2, M):
        t = add(t, x)
    z = [rng.choice(SIZES) for _ in range(M)]
    z[rng.randrange(M)] = 0
    print(",".join(map(str, z)), str(t).replace(" ", ""))
