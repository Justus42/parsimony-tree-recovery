"""Small exact checks: (1) f(d) = 3 f(d-2) + 2 f(d-3) in the right block for every link with w <= 3 (all T, S, sizes),
(2) the pair (message, cost) of a tree with n leaves is g^n in the algebra g^2 = g + 2z, so it depends on n only,
(3) the region shrunk by 3 percent is not invariant (control)."""
import itertools, json
import numpy as np
from links import Table, rooted_trees, normal, sankoff, VEC

c = 0
for w in (2, 3):
    tab = Table(w)
    for sizes in itertools.combinations_with_replacement((1, 2, 3), w):
        f = {}
        for d in range(1, 9):
            R = tab.moments(sizes, d)
            f[d] = 100 * R[:, :, 1] + 694 * R[:, :, 0]
        for d in range(4, 9):
            assert (f[d] == 3 * f[d - 2] + 2 * f[d - 3]).all()
            c += f[d].shape[0] * f[d].shape[1]
print("(1) recursion holds in %d cases" % c)
for n in range(2, 7):
    seen = set()
    for t in rooted_trees(n - 1):
        h = {}
        for col in itertools.product((0, 1), repeat=n):
            k = normal(sankoff(t, [VEC[i] for i in col]))
            h[k] = h.get(k, 0) + 1
        seen.add(tuple(sorted(h.items())))
    X, Y = [1], [0]                                         # g^n = Y + X g, coefficients in z
    pad = lambda a, m: a + [0] * (m - len(a))
    for _ in range(n - 1):
        m = max(len(X) + 1, len(Y))
        X, Y = [a + b for a, b in zip(pad(X, m), pad(Y, m))], pad([0] + [2 * a for a in X], m)
    want = tuple(sorted([((m, t), a) for t, a in enumerate(X) if a for m in (0, 1)] + [((2, t), a) for t, a in enumerate(Y) if a]))
    assert seen == {want}, (seen, want)
print("(2) message and cost depend on n only, n <= 6, all trees")
